import CharacterArithmetic

set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Erdos307.SupportParity

theorem row000_arithmetic :
    ArithmeticChecked 5 ⟨18670142354494247444532091747528788876091077092801861091638101731400424598159803504141166635295312650596987661249329924268240116216830443336188961000865827193963380632626166523594151343801275730, true⟩ := by
  unfold ArithmeticChecked
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply coefficientCheck_sound
    decide +kernel

#print axioms row000_arithmetic

theorem row001_arithmetic :
    ArithmeticChecked 13 ⟨16969516521558637854087490236412294267254158608867898593117253669165614890316418147036116986849067908261620516231282767277592723544141263936061091459909770865127106892883456906648697874873730894, false⟩ := by
  unfold ArithmeticChecked
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply coefficientCheck_sound
    decide +kernel

#print axioms row001_arithmetic

theorem row002_arithmetic :
    ArithmeticChecked 17 ⟨23945754042489903502816254820779006861430238700589010445834285171657764902912253832781513514668724151538983746233935466585950869382779085912670501302582137861319233291931109405105083988977592515, true⟩ := by
  unfold ArithmeticChecked
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply coefficientCheck_sound
    decide +kernel

#print axioms row002_arithmetic

theorem row003_arithmetic :
    ArithmeticChecked 29 ⟨30593441649583687024508451404981444573528465676431424882589924374260224966310290692768969912946728978365296674231115344881555809651878857375789337524094797593977599819053190792522830897382279091, true⟩ := by
  unfold ArithmeticChecked
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply coefficientCheck_sound
    decide +kernel

#print axioms row003_arithmetic

theorem row004_arithmetic :
    ArithmeticChecked 31 ⟨18728904132049161691213124551413729703199265235689915741339679199909585359935010130969349174263270718947008820550664487399984476431663186816502413074367266141294731172094513944563191379634706146, false⟩ := by
  unfold ArithmeticChecked
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply coefficientCheck_sound
    decide +kernel

#print axioms row004_arithmetic

theorem row005_arithmetic :
    ArithmeticChecked 37 ⟨25600532042170192393529870425071593052967012498430587411510460229391780995852101837780522426706316009077263399763730696368165119015891147137777589088784041692184097738745854098733205396739949205, true⟩ := by
  unfold ArithmeticChecked
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply coefficientCheck_sound
    decide +kernel

#print axioms row005_arithmetic

theorem row006_arithmetic :
    ArithmeticChecked 41 ⟨24384374090990000332148867657176158472984306123788349548827922772865393569081229986735474520513403440976096064512274648995005487420977019606567897806823450801284204607205364115763343785423746914, true⟩ := by
  unfold ArithmeticChecked
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply coefficientCheck_sound
    decide +kernel

#print axioms row006_arithmetic

theorem row007_arithmetic :
    ArithmeticChecked 43 ⟨6283342733979459568553473510454373086033738071653494654339775943380562260749780114907531239194001781731143472786142744041338243361203357009971453593111280683196404430170358761499132401690237598, true⟩ := by
  unfold ArithmeticChecked
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply coefficientCheck_sound
    decide +kernel

#print axioms row007_arithmetic

theorem row008_arithmetic :
    ArithmeticChecked 47 ⟨20021838795407811369774536242782284308432311425116075596486071316840695082418150356207945266106303516039943534079254296619333767560857104281614960677428996226820641654517502755922816963866950577, false⟩ := by
  unfold ArithmeticChecked
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply coefficientCheck_sound
    decide +kernel

#print axioms row008_arithmetic

theorem row009_arithmetic :
    ArithmeticChecked 53 ⟨4510198201592038562366017250799261338490838656394812044361479615123684609283203958271172968669819322136002863180132774012892963677026359987077688616061754574912985499654007799128504945769029128, true⟩ := by
  unfold ArithmeticChecked
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply coefficientCheck_sound
    decide +kernel

#print axioms row009_arithmetic

theorem row010_arithmetic :
    ArithmeticChecked 67 ⟨1673302526923396551427734201622443590539479913694084567681105584507186889097436633667083378210274743954855608324460196672610004186163147625034053911073558769911920581751020373573156542642552331, false⟩ := by
  unfold ArithmeticChecked
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply coefficientCheck_sound
    decide +kernel

#print axioms row010_arithmetic

theorem row011_arithmetic :
    ArithmeticChecked 89 ⟨15179140237811163791648650282959244893155191736581192869188316925391961293162736577348565061336839270555689753489401433141259150296510856178872914037045384101726181109194637943323655799028697286, false⟩ := by
  unfold ArithmeticChecked
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply coefficientCheck_sound
    decide +kernel

#print axioms row011_arithmetic

theorem row012_arithmetic :
    ArithmeticChecked 97 ⟨21465691952789884122273091855508994571426803077999265943197140890893814194577685625418006642464192588194024988278019300233726241261625616823357617529913034815940726813498329124374528101910049997, true⟩ := by
  unfold ArithmeticChecked
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply coefficientCheck_sound
    decide +kernel

#print axioms row012_arithmetic

theorem row013_arithmetic :
    ArithmeticChecked 107 ⟨32679647894402348034629936846796388332045223260122741654326007993522678209105815685942723563781352455589647381058212409302792297626697402392395765811288374836880268216595071491003381758087539396, true⟩ := by
  unfold ArithmeticChecked
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply coefficientCheck_sound
    decide +kernel

#print axioms row013_arithmetic

theorem row014_arithmetic :
    ArithmeticChecked 109 ⟨13915626676736543136586963330433877590702814150925384771855642237961086036848013093147991055726432378000825745101411495802013650629309908570476635490439824303608137462916570658740709238220775603, false⟩ := by
  unfold ArithmeticChecked
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply coefficientCheck_sound
    decide +kernel

#print axioms row014_arithmetic

theorem row015_arithmetic :
    ArithmeticChecked 137 ⟨19716578492406945338458090133031061739923904065224737276788858096975340991670982487650652472941943013218777342524844128584896427441910604273594993988342618016911991722054078006534910150653435252, false⟩ := by
  unfold ArithmeticChecked
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply coefficientCheck_sound
    decide +kernel

#print axioms row015_arithmetic

theorem row016_arithmetic :
    ArithmeticChecked 151 ⟨30967033363920039905955480284527147939135846558930457126389218900195226519575696033668883900802559576394166074069594335478122095234699055777022576809122596627352776654168869908812949096994998311, false⟩ := by
  unfold ArithmeticChecked
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply coefficientCheck_sound
    decide +kernel

#print axioms row016_arithmetic

theorem row017_arithmetic :
    ArithmeticChecked 173 ⟨12717979973529975603123267381168540096423588752429621696929913688951086103161156591625938099580879647778785283547980245373327130309334902730866179766809832255530739344493851731968102586183565138, false⟩ := by
  unfold ArithmeticChecked
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply coefficientCheck_sound
    decide +kernel

#print axioms row017_arithmetic

theorem row018_arithmetic :
    ArithmeticChecked 181 ⟨20628650844794597890988929782649620753384280626567368643646333231284577057133955954789403347294174721504716279260714689184927054805291869153495522085313146411324889759651940797015630619701320490, true⟩ := by
  unfold ArithmeticChecked
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply coefficientCheck_sound
    decide +kernel

#print axioms row018_arithmetic

theorem row019_arithmetic :
    ArithmeticChecked 191 ⟨30563156121799586184869278039239771912724628475998087482516554024495943500563291124422017579751402735432896120400791031490990114649305398853115224734772622672320886730977840666089889678356878677, true⟩ := by
  unfold ArithmeticChecked
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply coefficientCheck_sound
    decide +kernel

#print axioms row019_arithmetic

theorem row020_arithmetic :
    ArithmeticChecked 193 ⟨13101790905484708993874794304776574055040930136597944809847688065299574790902647149739547329099305091718912912592341306665408106025967865041094514053150045153625406459044623089626166538165437683, false⟩ := by
  unfold ArithmeticChecked
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply coefficientCheck_sound
    decide +kernel

#print axioms row020_arithmetic

theorem row021_arithmetic :
    ArithmeticChecked 197 ⟨28735343319990625145162731363378501519787026096665093529227531448330864579729053623705638221751749147488643015425295292154098955253000894046543276103124153905891645546726077118556054084921725905, false⟩ := by
  unfold ArithmeticChecked
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply coefficientCheck_sound
    decide +kernel

#print axioms row021_arithmetic

theorem row022_arithmetic :
    ArithmeticChecked 227 ⟨13502870245143737201044169199077741841518353594436644738238695711152643619512163500279728835293304112529996277252896735319584800755670745273443238325101601025074239686962363650814537671516300021, true⟩ := by
  unfold ArithmeticChecked
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply coefficientCheck_sound
    decide +kernel

#print axioms row022_arithmetic

theorem row023_arithmetic :
    ArithmeticChecked 229 ⟨4037559317620505678975130848071549806788338862780016714721626374819750912598387661560400789433203010082558310250379592400813987876959644746721228075726911463269688507652221504075034530500919717, true⟩ := by
  unfold ArithmeticChecked
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply coefficientCheck_sound
    decide +kernel

#print axioms row023_arithmetic

theorem row024_arithmetic :
    ArithmeticChecked 251 ⟨12535527508965164945107827232136492530799565126210120837250201051766805179884157948737906721180293100996464544625955067360385799800752352572499869405063938624993277620542045739890511719597670430, true⟩ := by
  unfold ArithmeticChecked
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply coefficientCheck_sound
    decide +kernel

#print axioms row024_arithmetic

theorem row025_arithmetic :
    ArithmeticChecked 263 ⟨2775379667617332823623372019813651244048413967920537386708266866833898487296076734144641623250198639622171215482989094178312419807025630327313941870885937771832484120702445722144808594679198074, false⟩ := by
  unfold ArithmeticChecked
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply coefficientCheck_sound
    decide +kernel

#print axioms row025_arithmetic

theorem row026_arithmetic :
    ArithmeticChecked 271 ⟨1766536885807779530697045342186773724511309481538839872734785092894355306331313785975293453752275003054620286469549008242190606373379305185922305750082405180774976054364784071391021498139165623, true⟩ := by
  unfold ArithmeticChecked
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply coefficientCheck_sound
    decide +kernel

#print axioms row026_arithmetic

theorem row027_arithmetic :
    ArithmeticChecked 277 ⟨372835472333971637251583616287120359302350963231159046871810629038288437978993350492662402114810766951628812039345230413367963646953236499743114910792779200114517952350912110777155906650314333, false⟩ := by
  unfold ArithmeticChecked
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply coefficientCheck_sound
    decide +kernel

#print axioms row027_arithmetic

theorem row028_arithmetic :
    ArithmeticChecked 281 ⟨3543459593283839498722966196769984457671616872014903549637347545569596850681256676155398768532044326668036751578546895780767033725315798657642335218915825947992747286450272132126081539447712432, true⟩ := by
  unfold ArithmeticChecked
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply coefficientCheck_sound
    decide +kernel

#print axioms row028_arithmetic

theorem row029_arithmetic :
    ArithmeticChecked 293 ⟨12487940144236368979536814261385462771161888850811152903018211498461564782234803635834456239566113769702409743973143765971941064282732702389578918061672670308205892889255668721573471929622792432, true⟩ := by
  unfold ArithmeticChecked
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply coefficientCheck_sound
    decide +kernel

#print axioms row029_arithmetic

theorem row030_arithmetic :
    ArithmeticChecked 307 ⟨9405679193238700204198598759645833248067892407949745659992228373322739781840670702469230630541525037344584640211784374322825241621262836051194716865188485343532212835851258720612575978886632165, true⟩ := by
  unfold ArithmeticChecked
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply coefficientCheck_sound
    decide +kernel

#print axioms row030_arithmetic

theorem row031_arithmetic :
    ArithmeticChecked 313 ⟨30615773733806667080889925259459840676935864496910344060538624099963995468756420269823102256965304773002143768017223268043668675789100299589894061247249152148678416690164990506710338234314047017, true⟩ := by
  unfold ArithmeticChecked
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply coefficientCheck_sound
    decide +kernel

#print axioms row031_arithmetic

end Erdos307.SupportParity
