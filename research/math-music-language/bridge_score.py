"""BridgeScore: formulate math as music.

Grammar (one voice per line):
  voice NAME: NOTE NOTE ...
  NOTE := PITCH/DUR@VEL     e.g. 60/4@8   (pitch MIDI-like, dur ticks, vel charge)
  transforms: transpose SCORE k | invert SCORE axis | retro SCORE | canon SCORE k

Semantics: pitch=location, dur=budget, vel=charge, excess=max(0, vel-price*dur)
is dissonance. Intervals are geometry; absolute pitch is status (re-earned).
"""
from fractions import Fraction
import json, math, sys

def parse(text):
    voices = {}
    for line in text.strip().splitlines():
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        name, rest = line.split(":", 1)
        notes = []
        for tok in rest.split():
            pitch, rest2 = tok.split("/")
            dur, vel = rest2.split("@")
            notes.append((int(pitch), int(dur), int(vel)))
        voices[name.strip()] = notes
    return voices

def transpose(score, k): return [(p + k, d, v) for p, d, v in score]
def invert(score, axis): return [(2 * axis - p, d, v) for p, d, v in score]
def retro(score): return list(reversed(score))
def canon(score, k): return score + transpose(score, k)
def intervals(score): return [score[i+1][0] - score[i][0] for i in range(len(score)-1)]
def excess(score, price=1): return sum(max(0, v - price * d) for _, d, v in score)
def freq(pitch): return 440.0 * 2 ** ((pitch - 69) / 12)

def render(score, price=1):
    t, events = 0, []
    for p, d, v in score:
        events.append({"onset": t, "pitch": p, "freq": round(freq(p), 3),
                       "dur": d, "vel": v, "excess": max(0, v - price * d)})
        t += d
    return events

EXAMPLES = {
    # 460: owner charge H_a against budget 1/a -> dissonance where delayed
    "erdos460_owner": "owner: 60/1@10 67/10@1 72/4@3",
    # Sidon: lags are intervals; anchored location changes the chord
    "sidon_lags": "lags: 60/2@2 61/2@2 64/2@2 70/2@2",
    # Collatz: cadence = strict descent of rank-pitch
    "collatz_cadence": "rank: 84/1@1 79/1@1 72/1@1 65/1@1 60/4@1",
}

if __name__ == "__main__":
    for name, text in EXAMPLES.items():
        score = next(iter(parse(text).values()))
        print(name, "intervals", intervals(score), "excess", excess(score))
        print(json.dumps(render(score)))
