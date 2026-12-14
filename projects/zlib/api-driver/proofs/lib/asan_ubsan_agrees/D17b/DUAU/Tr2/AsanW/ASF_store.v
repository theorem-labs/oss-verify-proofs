(*                      (                        , owner; split                                ;                   ; api r2
           , ASan+UBSan pin 82286177, lps         ): D17b/DUAU/Tr2/AsanW/ASF_store.v =               r14 (                         ,
   TOOLS         ) of the placed DUA r2 text                                (md5                                 , 0 replay lines): module paths D17b.DUA -> D17b.DUAU, AddrA ->
   AddrAU, DAImg -> DAUImg; FrameShA is NOT ported to AU (                     ): its Require is re-pointed to the placed AU D17b.DUAU.Tr2.AsanW ARepFrame, AU's     home of shad_div (same statement and proof;                       ). REVIEW lines decided by hand: REVIEW-SIZE AddrAU.img_hi * k (k in 0 / 1; 2 line(s)) is the disjunction form of an image-top ADDRESS bound, kept by name; REVIEW-HEX 0x10007fff8000: ASan shadow-layout constants (the same mapping on the AU runtime), kept with             rows as the DUA text's; REVIEW-HEX         is internal_alloc_placeholder + (dz - 16), already symbol + offset (dz =        on AU as on DUA); REVIEW-DEC 65536 / 1048576 are values (65536 also the image floor,         on AU as on DUA), unchanged. The walks are kernel-checked against the AU image (the cold build). The ASan headers
   follow. *)
(*                        (               , W10-asf,                  ; api r2         , ASan pin         , lps         ):
   D17b/DUA/Tr2/AsanW/ASF_store.v =           's relabel_a1 + repath_a1 of the 11-15         D17b/AsanW/ASF_store.v (0 replay lines), then            's tools:
              (relabelled symbol + offset sums under addr!),            (large offsets as `+0x..`),            (     runs <= 4); the 11-15 image top (a decimal 11-15 literal) = AddrAU.img_hi (8 uses) and its shadow (a decimal literal) = addr! (shad AddrAU.img_hi) (5 uses);
   initialized + 4 (4 uses); CI_OK = the ratified tier text word for word. Same names.
   Proof-only edits from helper            's        (      ,       ): r2 ARep's rt_hulls list starts (GOT_PGSZ, 8); (GOT_CFLAGS, 48) and holds (ATP + 16, 4),
   so the 9 rt_hulls closers `apply Kimg; clear; unfold AIMG_HI; lia` also unfold GOT_PGSZ, GOT_CFLAGS, ATP; rt3_hulls' RELRO shadow entry
   (Z.shiftr of a symbol + offset) is closed, so its `apply Klow; clear; lia` falls back to `apply Z.leb_le; vm_compute; reflexivity`.
        (                  ): the fake_untouched `do 16 (apply Forall_cons; ..)` sentence runs as 8 sentences `do 2 (..)`, the same body. *)
(* reloc14 70f468fffa121c4763e04efa5bba3c7e *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (dslasan) *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr Tac ITree Nodes Decode InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF ITreeAU2 StepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AProto. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ABytes. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AQConst. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AKitQ. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ADepot_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ARep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ARepQ. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ARepQP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ALayout. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AHeapP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ARepKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ARepFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AKit2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AsanW Require Import AModelFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ASecFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ASec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ASecFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AsanW Require Import AFreeModel. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AFreeRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AFreeGeo. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AFreeRead. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_afree_tail. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_afree_icpt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_afree_arep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AFreeStoreK. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AFreeStore. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AFrameD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ASF_kit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ASF_read. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ASF_fast. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AQDrainKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AQDrainKit2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import LiaTier0U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ARepFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ASF_store () := KReplay.lz_vm "##R>I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2leK!s`?2!sD=8positive!sKI3!t6@1!u6,4Init5Logic2or00!s@83and!uM>3add!tcG1C<9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b4DUAU3Tr25AsanW5ABase7AIMG_HIC>!t%n9ASF_store7CANSEC15Kinds7kfactsSC9!t;Z3Lib8RunConst4ATOP!vs=sub!vNv4sclr!s~wi!s~zablk!zm9eq00!wP\4Spec9AsanEmbed4shad!wR=div!uRp7AQ!xq$3qsz!yc`5Frame=disjoint_fromK!vL19Datatypes4list02I!sF<prod00K!sFA1!t-B1!uG\6Common7RunDraw:atop_rangeI4!w`&9micromega:ZM!s1';!wu%!t9$!#4p3!tm30K!sr56VarMap1!v;$!sD>!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kin!wo$!t|D5!sJF3!sJF4K!ulL!te77EnvRing5PExpr!sI8!st13Op2!tg8!sp22K!vbA!{3=6option02!wk<8B!uI&C!z\@CZ!sT$Checker_soundK!#5#:1!xb=bool!}S?!sF$1!tZA=!tZ0C!{R<4findK!sq@!}'02!wwD5Psatz06!sOK!x#=3nat!sEC1!u2N1!~o@3!sD@!{2F3!{2I!#ARp!#@O+8sclr_int!#<29x!#C^>mul!te{i!te&!t-{ablk_int!|x83and!#G'94True!#6Y7!xF24!#5lE6!zEN3!|$K5!sOK7!u;E5!~a69SatDivModCZ_div_nonneg!s,&!yC<7div_modC!w78not!s`<6modulo!sF<=mod_pos_boun!#C'<2lt!siAneg!si25!ug$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!y[=1!#C`_9LiaTuning9zify_done!xhK4!xh>3Pol!#;=-!#P,53".
Local Ltac Stdlib.micromega.Lia.lia ::= lia_tier0u.
Local Ltac OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.StoreFast.tlia ::= tlia_u.
Local Ltac OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.StoreFast.lia3 ::= lia3_u.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Notation WfS sp t UB gq nodes store lst eb gl :=
  ([(sp - 4096, sp); ((addr! (AddrAU.d__ZN6__asanL8instanceE + 0x370)), (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x398))); (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE, (addr! (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE +0x81030))); (AddrAU.d__ZN11__sanitizerL30internal_allocator_initializedE, (addr! (AddrAU.d__ZN11__sanitizerL30internal_allocator_initializedE + 4))); (ADEPOT_LO, ADEPOT_HI);
    (t + 80, t + 112); (t + 2128, t + 2132); (t + 2784, t + 2792); (t + 2800, t + 3169);
    (UB - 16, UB + 8); (shad UB, shad UB + gq);
    (nodes, nodes + 1048576); (store, store + 8388608);
    (lst, lst + qsz lst); (eb, eb + qsz eb); (gl, gl + 8)]%Z) (only parsing).   (* [comment removed for export] *)

(* [comment removed for export] *)
Local Lemma sclr_int : forall a n, sclr a n -> 0 <= a -> a + n <= 18446744073709551616 ->
  exists k, 0 <= k <= 1 /\ a + n <= 2147446784 + k * 18446744073709551616 /\ 17594333495296 * k <= a.
Proof. intros a n H G1 G2. unfold sclr, KLS in H. destruct H; [exists 0 | exists 1]; lia. Qed.
Local Lemma iclr_int : forall a n, iclr a n -> a + n <= 18446744073709551616 ->
  exists k, 0 <= k <= 1 /\ 4096 <= a /\ a + n <= 65536 + k * 18446744073709551616 /\ AddrAU.img_hi * k <= a.
Proof. intros a n H G2. unfold iclr, AIMG_LO, AIMG_HI in H. destruct H as [? [?|?]]; [exists 0 | exists 1]; lia. Qed.
Local Lemma ablk_int {rc : runConstT} : forall lo hi, ablk lo hi ->
  exists k, 0 <= k <= 1 /\ AddrAU.img_hi <= lo /\ 17594333495296 * k <= lo /\ hi <= 2147446784 + k * 18446744073709551616 /\ hi <= ATOP.
Proof. intros lo hi H. unfold ablk, KLS, AIMG_HI in H. pose proof atop_range. destruct H as [[? ?]|[? ?]]; [exists 0 | exists 1]; lia. Qed.
Local Ltac band_int H :=
  let k := fresh "k" H in let A := fresh "KA" H in let B := fresh "KB" H in let C := fresh "KC" H in let D := fresh "KD" H in
  let G1 := fresh "G" in let G2 := fresh "G" in
  lazymatch type of H with
  | sclr ?a ?n =>
      assert (G1 : 0 <= a) by (atop_facts; unfold AIMG_HI, AIMG_LO, KLS in *; lia); assert (G2 : a + n <= 18446744073709551616) by (atop_facts; unfold AIMG_HI, AIMG_LO, KLS in *; lia);
      destruct (sclr_int a n H G1 G2) as (k & A & B & C); clear G1 G2
  | iclr ?a ?n =>
      assert (G2 : a + n <= 18446744073709551616) by (atop_facts; unfold AIMG_HI, AIMG_LO, KLS in *; lia);
      destruct (iclr_int a n H G2) as (k & A & B & C & D); clear G2
  | 4096 <= ?a /\ (?a + ?n <= _ \/ _ <= ?a) =>      (* [comment removed for export] *)
      assert (G2 : a + n <= 18446744073709551616) by (atop_facts; unfold AIMG_HI, AIMG_LO, KLS in *; lia);
      destruct (iclr_int a n H G2) as (k & A & B & C & D); clear G2
  | ablk ?lo ?hi => let E := fresh "KE" H in destruct (ablk_int lo hi H) as (k & A & B & E & C & D)
  end.

Section CANSEC1. Context {rc : runConstT}.
(* [comment removed for export] *)
Local Lemma aobj_int : forall a n, aobj a n -> AddrAU.img_lo <= n ->
  AddrAU.img_hi <= a /\ a + n <= ATOP /\ exists k, 0 <= k <= 1 /\ a + n <= 2147446784 + k * 18446744073709551616 /\ 17594333495296 * k <= a.
Proof.
  intros a n H Hn. unfold aobj, sclr, iclr, KLS, AIMG_LO, AIMG_HI in H. pose proof atop_range. destruct H as (H1 & H2 & H3 & H4 & H5).
  split; [lia|]. split; [lia|]. destruct H4; [exists 0 | exists 1]; lia.
Qed.
Local Lemma aobj4_int : forall a, aobj a 4096 ->
  4096 <= a /\ a + 4096 <= ATOP
  /\ (exists k, 0 <= k <= 1 /\ a + 4096 <= 2147446784 + k * 18446744073709551616 /\ 17594333495296 * k <= a)
  /\ (exists j, 0 <= j <= 1 /\ a + 4096 <= 65536 + j * 18446744073709551616 /\ AddrAU.img_hi * j <= a).
Proof.
  intros a H. unfold aobj, sclr, iclr, KLS, AIMG_LO, AIMG_HI in H. pose proof atop_range. destruct H as (H1 & H2 & H3 & H4 & H5).
  split; [lia|]. split; [lia|]. split; [destruct H4; [exists 0 | exists 1]; lia | destruct H5 as [_ [H5|H5]]; [exists 0 | exists 1]; lia].
Qed.

Section Kinds.
Variables (sp t mb msz UB gq nodes store res ctx lo lst eb gl : Z).
(* [comment removed for export] *)
Definition kfactsS : Prop :=
     (ATOP <= lo /\ lo <= sp - 4096)
  /\ (sclr t 4096 /\ iclr t 4096 /\ 4096 <= t /\ t + 4096 <= ATOP)
  /\ (17594333495296 <= res /\ res + 137439023104 <= ATOP)
  /\ (ablk mb (mb + msz) /\ mb + 6144 = UB /\ UB + 8 <= mb + msz /\ mb + msz <= ATOP
      /\ (mb + msz <= t \/ t + 4096 <= mb) /\ (mb + msz <= res \/ res + 137439023104 <= mb)
      /\ (mb + msz <= nodes \/ nodes + 1048576 <= mb) /\ (mb + msz <= store \/ store + 8388608 <= mb))
  /\ ((addr! (shad AddrAU.img_hi)) <= shad mb /\ shad UB = shad mb + 768 /\ 1 <= gq /\ shad UB + gq <= shad mb + msz / 8
      /\ shad mb + msz / 8 <= 17594332446720)
  /\ (sclr nodes 1048576 /\ AddrAU.img_hi <= nodes /\ nodes + 1048576 <= ATOP /\ sclr store 8388608 /\ AddrAU.img_hi <= store /\ store + 8388608 <= ATOP)
  /\ (sclr ctx 65536 /\ AddrAU.img_hi <= ctx /\ ctx + 65536 <= ATOP)
  /\ ((lst = 0 /\ qsz lst = 8) \/ (res + 4096 <= lst /\ lst + 8192 <= res + 137439023104 /\ qsz lst = 8192))
  /\ ((eb = 0 /\ qsz eb = 8) \/ (res + 4096 <= eb /\ eb + 8192 <= res + 137439023104 /\ qsz eb = 8192))   (* [comment removed for export] *)
  /\ (gl = 0 \/ (res + 4096 <= gl /\ gl + 8192 <= res + 137439023104)).
Hypothesis KF : kfactsS.

(* [comment removed for export] *)
Ltac kind16 tstack timg tt tch tsh tns tlst teb tgl :=
  cbn [disjoint_from];
  split; [tstack|]; split; [timg|]; split; [timg|]; split; [timg|]; split; [timg|];
  split; [tt|]; split; [tt|]; split; [tt|]; split; [tt|];
  split; [tch|]; split; [tsh|]; split; [tns|]; split; [tns|]; split; [tlst|]; split; [teb|]; split; [tgl|]; exact I.
Ltac kfacts := pose proof KF as KF'; unfold kfactsS, AIMG_HI in *;
  destruct KF' as (F_lo & (Ft1 & Ft2 & Ft3 & Ft4) & F_res & (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8) & F_sh & (Fn1 & Fn2 & Fn3 & Fs1 & Fs2 & Fs3) & (Fc1 & Fc2 & Fc3) & F_lst & F_eb & F_gl);
  band_int Ft1; band_int Ft2; band_int Fn1; band_int Fs1; band_int Fc1; band_int C1; clear Ft1 Ft2 Fn1 Fs1 Fc1 C1.   (* [comment removed for export] *)

Lemma KS_img : forall A k, AddrAU.img_lo <= A -> 0 <= k ->
  (A + k <= ADEPOT_LO /\ (A + k <= (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x370)) \/ (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x398)) <= A) /\ (A + k <= AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE \/ (addr! (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE +0x81030)) <= A) /\ (A + k <= AddrAU.d__ZN11__sanitizerL30internal_allocator_initializedE \/ (addr! (AddrAU.d__ZN11__sanitizerL30internal_allocator_initializedE + 4)) <= A))
  \/ (ADEPOT_HI <= A /\ A + k <= AIMG_HI) ->
  disjoint_from (WfS sp t UB gq nodes store lst eb gl) A k.
Proof.
  ltac2:(KReplay.run1z (kr_t_ASF_store ()) [] "#'6op%1p%2p%3p%4p%5p%6p'2p'3g0000S10Q10g000NS11g000jS12g001HS13Q!s%Og001mS14O1O1S15O1S16O1S17O1!s$/S18O1S19O1S1:!s9';O1S1<f1O2Q!tT$2RS1=f1O2S1>g0030S1?g003JS1@!sH%3eS1Af3f2O2S1BQ12!tV/4BS1C!tp4C!s+-!s/%C!s>1!u1&DO1S1E!ti'F!u51!s$3S1GO2Q1@Q1?Q11Q!tY1!t<1!tZ2CQ!t&3S1H!s73I!v0$!sz1!se+!sT4Jf3O2!t]?!v&8C!s%-!s5%E!t#1!s$7S1K!ti?!t-5!sD;!w;&LO1S1M!t&'NO1S1OO1S1P!tQ?Q!uf'!wBD!tC2!ux5!tN$R!t;=O1S1S!s1,T!us3CQ!sE/U!tg%!s$%!wU$!vG8!t^;!u&/!s%%!th@!s$/S1Vf3!tk&Bg004g!tS%p,2KFg006B!t]$!|T&7oS1Wp,2rcO1p,2lo!s`$!s0$g009:S1Xp,2sp!u3$!}i$YO2S1ZO!},$[!sq%g009WS1\p,1tQ!sG%]!s=%:o!s:-^!u~'Yp,1tO2S1_!s5$A!sJ-`Q!t]+O2S1aO2S1bO2S1cO2S1d!u1+!{<:!s%>C!s%R:!v{9e!s=7!s$;S1fp,3resO2S1g!uc'3res!u6LC!s2:3Q1;!t5,hO1!s$ES1iO2S1j!w%1kO2S1l!x7+<G!sB$p,2mb!t|$2mbp,3mszO2S1mO3S1n!sP%=_S1oQ10!sL'!uIFD!tU%p!tb/q!s1,r!zd$UBO3S1s!xV'A!s9$!t'$6O1S!yO%uQ1mO2S1v!sL'm!uK1w!#5X,m!z+%!s2$`!tx$!z{%x!sJ1!wm%!s4$j!sL-y!sL15nod!sN+A!s6'!tl$hO1S1!vD${!sf-|!sc/store!sc-!s6$!vV1!x8&S1}O1S1~O2S20!su,21O2S2!s0$3O2S24O2S25O2S26O2S27O2S28!|3LC!yi'!{d5!s;%8O1!s$KS29g00>9S2:!t}%1!#5N%!y9$!s;$UBO1Q1AQ!sH+!tn$qO1S2;O2O3!u'-4O1p,2gq!#6:+A!sj,!s@&S2<!st0g00?F!zi%Q!y<$2=O2S2>!w6%2>!#39c3Q!~\Q!#6v$S2?!s,%@!w^'\!yM,zO2S2A!#5%Q!w}5!|_$S2B!t`D1S2C!{',S2D!tI'{!|N02E!tw+!za&!zG$F!sT&!sj$!{2&S2G!s9$0!sg1HO2S2IO2S2JO2S2KO2S2LO2S2M!u|-3ctxQ1<O2S2N!t%-3ctxO2S2O!|6'!sN-P!t51QO2S2RO2S2S!}^'!z1&p,3lstQ1=O3!s7%g00?cS2T!s?%O1Q1tO3!yv-!#7>&YO2S2U!sL&!sE0!sv$2Q1:O1S2VO2Q1jO2!{G'!s~,2VO!}R$W!xe%X!tg42eb!tf-!sa$2eb!t`32U!s=%!tQ/2ebQ!tH7!se%!tG'Y!tG%Z!tD$!tA&gl!tA&!t&,gl!#48+2gl!t#,S2[!sh%\O2S2]O2S2^O2S2_O2S2`O2S2aO2S2bO2S2cO2S2dg00A<S2eg00BMS2fg00BmQ10Q10O2S2gg00CMS2h!s9%Q1Zp,2spO4Q2fQ2gQ!s?,IQ1J!s=6KQ1Q!s=6TQ1U!s=6GQ1V!s=6!#?M%!|s/M!{},iO2S2j!sL8!|x+!#F$$2k!|]/lO2S2m!t=I!#Ck-!#M''S2n!s1,oO2S2p!sc5CQ!sL/qO2S2r!tBI!#Ge'S2!~P$t!sL8CQ1O!uL/uO2S2v!uLON!se,O1S2wO2S2x!sV/!#@K0!#4Z0S2yO2S2z!t?6X!#>=+7O1S2{O2S2|Q1u!sR5!#9[+2<!sD4!#6r+{!sB7!#5=$20!sB6!~V%!~_'!~G,O2S2}!sV6!~=$!}c'!}S'O2S2~!sS7gl!}7+1tO2S30O4g00CmS31Q2gO1O3!s$AS32f6f5O3f0Q1[Q2!#GJ$dQ2cQ2eQ32f:f9!sC%!s@%]Q1c!sC,>f=O3pB1000f0!sC&1@Q1^Q1b!sL,BfA!sL/!sC$1@Q1_Q1a!sL,FfE!sL/!sC'1@Q1lQ2b!sL&JfI!t]%!s:$1@Q28Q2a!sC&NfM!sC$!#@S%nQ27!sC,RfQ!t-/!sC$1@Q1sQ26!sL,VfU!sL/!sC$1@Q1vQ25!sL,ZfY!sL/!sC$1@Q1wQ24!sL,^f]!sL/!sC$1@Q1xQ23!sL,bfa!sL/!sC$1@Q1yQ22!sL,ffe!sL/!sC$1@Q1|Q21!sL,jfi!sL/!sC'1@Q2@Q2`!sL&nfm!vE%!s:$1@Q2MQ2_!sC&rfq!sC%M!s@$AQ2L!sC,vfu!t--!sC%1@Q2DQ2K!sL,zfy!sL/!sC$1@Q2EQ2J!sL,~f}!sL/!sC$1@Q2FQ2I!sL+p+01Cp+01B!sR/!sI$1@Q2GQ2H!sR0Gp+01F!sR/!sI'1@Q2SQ2^!sR,Kp+01J!uc%S!sF$NQ2R!sI0Op+01N!su/!sI$1@Q2OQ2Q!sR0Sp+01R!sR/!sI'1@Q2XQ2]!sR,Wp+01V!tI%!s@$1@Q2ZQ2\!sI,[p+01Z!sI%ZQ2\g00DMS33!#@M%Q1!#Q~X!s%;C!s%:!#RYH!#:s-!s$1S34!s1,5!sL;!s$ES36!#CB/37!uu$!s8'!v#~!v#&CQ!u@,!s$]S38O2S39O2S3:p-0!s%/Q10Q31g00E`S3;O1g00FLS3<Q!s3'lS3=Q10f!uv$>g00GJS3?Q10!sE$GhS3@g00HLS3A!s;'I7S3Bg00IVS3CQ3Cg00J6S3Dg00JVS3EQ!sQ&Q3BQ!sG$Q!sB$K:S3F!sB7f3O6S3GQ!s`9!s=<!sr94O6S3H!s[R5O6S3IQ!u1=^S3J!sB:LBS3K!#IC$LmS3LQ10!#I$$3Mg00MPS3Ng00N7S3O!sA$4O2S3PO4g00NZS3QO7!td;6O6S3RO7O7!sJ=7O6S3SO7O7g00O:S3TQ3CO1Q!t}9Q!tx$Q!ts&=O2S3UQ3NQ3PO4Q3QO7S3VO8g00O\!se,DO2S3Wg00P>f0f2g00Q0g00QJS3Xg00QjS3Y!#Iq$!s6$RJf0f2O2Q3YO3dg00S6!t<%f1O3O4S3Zi204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123i244__p!s4%4i254__p2!s4$5i264__p3!s4$6i274__p4!s4$7i284__p5!s4$8!|461@f!#5W$@f2Q1@f!#UR'Yf0O2f4!#SA$f5!#dl$>!#78$pB1123!s+$4!s+$5!s+$6!s+$7!s+$8f0Q2cQ1aQ1^Q1]Q1[p,1tp,2KFO7i297__arith!uc$9!t@$=!#bk%3[ei2:1H!sA$:Q3[Q!#7Q+!~H'!#Ek&!s%42fQ3;g00SUS3\g00TAS3]!zf%TjS3^!s1%USS3_Q!s%7g00V2S3`!#3h$aO1S3bO1S3cO1S3dO1S3eO1S3fO1S3gO2S3hQ!t-$Q!t%$!sj$`!#6T$i!s9'`O2S3jO3S3kO3g00VQS3lO2Q31Q3;O1O3Q!#4G+W=S3m!s\$!s+/=Q10f6O2f8g00W[S3n!zc$O4f2!sI08O2f4Q!sD+O4f1!so67O2f3!sL,f8!s>&5O2S3oO4O4S3pQ!#5d%Q3@!#4Me:O6S3q!}UB!#3/$!#nF%2S3r!}Z$!}k$38O2!}b+sO7S3tQ!~R+!to:!t:>g00X9S3u!tE-MO2S3v!#3&&~O2S3wO3!tP$r!tH+x!tC_Q!t>0CQ15!u]%y!tC'zO2S3z!tC2!t@mDO2S3{!s4'6O2S3|O3S3}!t>y2kO2S3~!uS'tO2S40!uS&}!t;n{!t0'rO2S41!|p$X\S42Q3~!t5K!{2P;O6S43!w?NLO2S44!tu'iO2S45!xT2!v%iPQ3MO3S46!x@:!si?!s[&!tr%!#D/j!s%Y}O1!s$uS47O2S48!w7'8!s$1Q3WQ3Z!#=1$!#<}$!#<t$!#<l&;4__x!s4%;i2<4__x!#<^$<i2=4__x!#<^$=i2>4__x!#<^$>i2?4__x6!s4$?i2@4__x7!s4$@i2A4__x8!s4$A!#=n$!#=f$S49!#;'A1@f8Q11f1Q38O2S4:O2S4;!#ay$f8!#4m$4<f2O2S4=!s=,zO2S4>!#z2'Af6!#9$$!s6+8!}^$Q1Af7f9O2S4?!#cc'!sD%rO2f9O3Q1@f?!sZ,iO2f7!#>_$!s9$7Q1YO2f8!s~/YO2Q47O2!#?#'!s+M!#?Q&;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!#?{-S4@f0Q1gQ37!#\G&!#\k&!#n\$p,2UB!#vW&res!#Ls+p,1tf1fHfQfqfufyp+01Ep+01IOB!#@A,`!uJ$S4Ae!#@;%4Ag00YCS4B!#|9%p+01Qf1f0O5g00ZcS4C!x3+!#BI&=f0!vI$f0!#q%&O!x%$!#m&'`Q1A!}LK!#P$>S4Eg00[=S4Ff0!u1&GO2S4H!wq%4FQ1ff0O2S4I!#Bk$!tW%Ji2B1k!z\$BS4KO2Q!u<%4K!#Sk+bp+01a!#\?$0Q4J!uV'>!zg%!uO0L!uO04EQ4Ff1!t^&MO2S4N!t^/1O2S4O!t^'!t@,fp+01e!t@%!vg'!{B%f3!t>1P!t>64!t>&QO2S4R!t>/4O2S4S!t>+!sa55!sa&TO2S4U!sa/5O2S4V!#{,%!tw+jp+01i!tw%!sp17!sp$O2S4W!sm/!~3$X!sm&!#F{-Q49Q!{;dVf_p+01@p+01Dp+01Hp!#Yj&W!{D+!{92[Z!{6-[f0O4Q!{//!zi&_!zo1<Q4G!~u'4FQ2Cf0O2!yn,O2S4Y!yk'Z!yk,Z!vX+20p+01o!yk+Y!t:$L!t::M!t:11!t:/!sy,4p+023!sy$!y-&!sp5!y&$[!ss/4!ss0!s\9T!tN15!sY,!tL,8p+027!uG%!sh5Ff8!yq&\!sr18!sr-!s[59!s[&]!s[19!s['!tM,<p+02;!zH1!sj%;!zH&!sg/<!sg+!#N?4!s%5Q10!#LA&!#L?&Q3>!#JfZ!#Xf<!#X4<!#Wq:Q3R!s@<S!#Yvh8O6S4^!s[<!#W=D2CO2S4_!#W=04`!t>;9O6S4a!#Dg$q!#Xz$!#Y$&!#Ct&V!#@dB!#?Z-!s+$!#@6$!#@-$8i2C4__p!s:%Ci2D4__p!sB%Di2E4__p!#@J$E!y#?!#V]%!#VZ+f4Q1@f!#lQ$@f!#m#$1!~y&S4b!#?-$f8!#3$&O!#VuR!s+$C!s+$D!s+$Ef0Q2_Q2KQ2AQ2@Q28Q1lQ1dQ1[!#66+2KFO:!#W10!$&y'4c!#5`'c!#W0SQ3\!#Uv&!#V#1eO2S4dQ3jO3O3S4eQ!#Uj8Q!#T9E!#RjDx!#J}izO3S4f!#P?s~Q3yO3S4g!#Sv04h!t'g|Q!#Q-&4g!t$+i!u,i41O3Q42Q3|!t$+j!#P|Y!#PaI{Q!#PK5S4k!uFf44!#PN%l!wM2m!#PQI!y/$!#MyY!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$!#MA/!}9B4;Q!#Ln'2Q1zO2!#Lk&4?!#Cm$n!sD&9!#Lh'8f:O2O2S4o!#Lh+9!#Lh$:O3S4p!#Lk-9!#Lk,S4q!s<,!#Ln%S4r!t<$>!#Lj~!#Lj7!#DR4!#DJ6!#C[$!#DN+!#5K$f1fifr!#DC+p!#vB&fp+01j!#Lp/{!#?b%s!#5{'sQ4B!$;^,fy!#Ll$!#D^6!sf%!#KC&I!#6s+!vn%t!xS$BS4u!#DK+u!#@[+Cp+02B!#DK't!#DK,!t#%!#Jd&O!t#/!sf,Gp+02F!#D8-!s]%!#J'&S!s]0!sF,!#Ih&V!$Ds,!s{+Kp+02J!#B@'{Q!#IP'X!sU-!#B-F!#<6/!#B7~!#B7~!#B7L!#At<4a!sq<q!#6L>!s@:!#B2;<O6!#A~-!sK9=!sK/!#BMm!s+$C!s+$D!s+$Ei2F4__p9!s4$Fi2G5__p10!s5$Gi2H!s5$!#ro$H!yZH!#BjEf7!#\J%@f9!|]$b!#5d$!s$%f;!#Bum!s+$F!s+$G!s+$H!#C/%HQ2FQ2EQ2D!#C87!#4|%2KFO=!#C81!$FG&4v!#4;'v!#C8mfO2S4w!#C8%!#C5~!#BkIwO3S4x!#BksvQ!#nCS!#C/D!#BOD!#AoD!#@sD!#@8Kx!#@8~!#@8Y!#>z$1Q1~O2f!#T6%!#?3$!#@F&4nQ4oQ4pQ4qQ!#??%<!#??~!#??B!#\c=!#??3!}R$f1fxp+01Bp!#ag&!#?8$p+025p+029!#?B-2!#c%&y!~,+y!#?B$!$R%&f|!#?B>20!#?B0!~}&!#?B$z!w]$BS4{!#?B+{!#=]+Rp+02Q!#?B'z!#?B/20!#?B0!t#+!sf,Vp+02U!#?B020!#?B0!s],!sF,!#?B-!$\R&!s{+Zp+02Y!#?B&20!#?B0!sU'!#?BIQ!#?<~!#?<~!#?<8!#Ys=!#?<R4`!#YJ%Q43!#>&-!#>+~E!s+$F!wvB!#=X=!#YA%!#=X$Q4b!#Y9$f9!#=H-!#=Jif0Q2^Q2QQ2NQ2M!#=833ctx!#=6$;!#=60!$[T%4|!~,+|!zk3Q!#<w8!#<n$aO2S4}Q3kO3S4~Q3lO2S5!{'+O3S5!{0-!$-n,2O2S52f1!$-q+S53!{O[HQ3s!#}Dk!#|\$<O2S54O3S55!#}OU!s[%!#:j/!#:^K4!#:1,@f2Q4:!#9m'1!tf$!#9~,2!s7$!#9e6!#9A04f0Q37!#8J-3ctxf1f{O5!#8&,P!#8&$56!x{'56Q4B!$aX'p+01@!#8'?P!#8'/!yr%O!xY$!|r%BS58!#8%'58!#6D+ap+02`!#8%&57!#8%0P!#8%/!s}'!sd,ep+02d!#8#1P!#8#/!s[+!sD,!#7},!sD%!sw,ip+02h!#7{'P!#7{/!sS%g00]:!vm$!$qU%mp+02I!#q:8!$eP$2mbO2S59!s9&4I!s9&!s6&1m!v\&w!~x'S5:!vU';!vU,;!tv,np+02m!vU+:!vU,!t4,O!t45N!t4-!ss+!s'%1!vd-!sj,S!sj5R!sj/!sS0V!sS5U!sS+!t=,6p+03!$YO$!sb,X!sb4!#w=%!#q2%w!x2-!#w=$9O2!sZ;]!sZ+!tD,:p+03!$ZP%!si';!si=Ff<!#q:,w!sH8=!sH/!t8,>p+03=!#Vs'!sW-?!sW/g00^ZS5<!$tw&Ap+03!s'$@O2S5=Q1ZO2!$~s$sp!sB$!uy+!sW$5=Q!%-D'J!sF+S5>!sI1!%+|&Q!sI-?!sI1!%&R&U!sI-@!sI1G!sI&V!sI-A!sI02j!sI%2m!sI-B!sI1p!sI&r!sI-C!sI1!$yH%2v!sI-D!sI1x!sI&z!sI-E!sI1|!t}&u!sI-F!sI1!$c[&!ss&<!sP-G!sP/!#[n,11Q1{!sN-H!sN2!#Cz&11Q20!sN-I!sN1!$oh&1Q2}!sL-J!sL1!$nb%1Q2~!sK-K!sK2!$n'&3!t>/Lg00_5S5MO2S5NO2S5OO2S5PO2S5QO2S5RO2S5SO2S5TO2S5UO2S5VO2S5WO2S5XO2S5YO2S5ZO2S5[!#FD=Q!#MO1!#>i8cO2S5!s:2bO2S5]Q4~O3S5^!#Tp%S5_!si&5_!#?0+!#T~-!$F}34O2S5`f2!#?5-a!$GO+o!$GB-O4S5b!#?QZ!#y'D36O2Q3N!$>g&5O2S5c!#>|'S!$@H\!#?W?cQ3NQ44!t6+!#Sp?4Q3Ng00_QS5d!u%$!$F='!$Ht$5e!#n3$5f!#o4'!u'Bg00`4S5g!vjm!#Bn'rO3S5h!$@W,G!$JU+5iQ4^O7!#Jm>!vT@!s}$4_!su+j!ua0!uE;!syE!vW+!#K{$!#Wgb!#Ky6!}5>!#:A$36f3!$U;$!s7%f4!s2%1f5Q1Xf3Q1YO!#9{%!#8W$!#E$$f3O2S5k!w,$S5l!$>/$@f9Q11Q5k!$%I$5m!s^+!s[$3!}6%nQ1Xf5!s~&f;!#XQ9!#X3B!#Li5f0!#;G-CO!#9{,!t]$o!#5e+!#<-$Cp+03BO2S5p!#;d1CO!#<+0p!#;a1C!uP-5p!#;[1!sC$!#6[$qQ39p,2lo!#G{-!to&B!sR$f1p+03;p+03?O<!#H4$!#G}&<Q5>Q5[!x03!#UQ2!#M$D!}$R!#UN;!{Q]!}K&I!}K+!#5zF1J!#5z%P!#{u+5rQ3I!}6%!#6z[1V!s~2S5sQ!$bV$!~4,r!#NKO!}0/!}#3?!#UN&!{q,!$hL$5t!z5-f0!{v$!%Iq+1Q1Vf0O2S5u!$_r$!se,1!#Rw$v!se/1O2!|Y-!#O?1!|;/!#E@%A!zB+AO2S5w!}j&!%<?,5w!{\2B!{;%y!sF-!{_0!sF&zO2S5{!sH'GO2S5|!t6$!t@+>O6!#P^%5<Q5?Q5Z!#4W5!{M~!{MB!#]u<!{gdK!{gQQ!{g6}Q!$jA+!tt:sQ3SO7S5~!{7/}!{7\!#9A;?!#]h/!y,'t!yM-!{<&!$gr%Q1@Q5uf5O2S60!#6?+v!sW/!{-L!#8C'5xQ5z!zR-!#7p/!zR%61Q!zB57!zB-@Q5Y!zB~!zBo3R!zEeT!zEQU!zE562!zB&!y{062!y{~!y{$f4!y}-!#4+'!y}%!y{&!yq2!sK,!yqYyQ!yTDAQ5X!yN~!yN55iQ3H!~_AI!#E{F5iQ5sO7!w{V!wi4!wZ'G!#bY&!~I$!%Zx-5v!#8\$63!wV$V!wVG!wJ%1@!wJ${O2!wL35!wL-BQ5W!$S901!tp+!$r|+`XS64!#~e25\!$Bl&65Q64Q3j!#QN'g00aD!s-&mQ!$H}%!sT$S66!$r_3!s%%gO1S6!%>[$2S68!sL067O2S69Q5]!%8I$Q3l!zv%S6:!#R-%64Q4e!tU2Q!t;+!sv+4w!sk5!sh':!#Sd24d!tz1dO2S6;!sg&!$%H$!tK+!sX26;!ue&<O3!td=9!s],5]O3S6=!tg@!wJ54}!t5&>O3S6?!uvE3h!uvE!t5/!u6A8Q!u$3!#VR,!s$1S6@!#Vc8!#V:$f2Q5`!$w#$=Q10f3O2S6AO4S6B!#VNC!#73=g00bVS6!#{6$_Q3{!$'p$5e!#FC&6D!#oBe!#U'%Q3N!s7'4Q!tB%3{Q48!uw$!t>'E!t>C!#5'T!s@:r!s@<}Q!#:$'!#5c<!#T`$S6F!v?aU!#rB/S6G!su`54!#KJ06H!#VQe!x3,!$VY$iO2!ww+!xmK!s`%lO2!xu&!#>4+!$06\Q!#71-1!$\T&3!#8z$S6IQ!#LG$!#Vm$S6JQ4[O2S6K!#9R%5l!#E6,k!#Le-!#E-'!sC,!#Dz+2!#9t-k!#>I-!#>l'O!#N',2O2Q!#W[$S6L!s:$=f4O2S6M!s3$<!s3%N!#NF+5f6O2S6OQ1Af7!w3%!t/%!s5$l!%/c&!$1HXf0!$0>$,1t!#;7'Cftfup+03?p+03@p+03AO9S6P!#;M$!s+$!#V7$CQ5V!#;S<!#4o,!#4CD!#3^D!~hE!}1E!|\E!|/xo!|/\q!|/}6IQ6KQ6LQ6MQ!z-+!y}+o!y}1q!y}aQ!yS6DQ5U!yS~!yS~!yS~!yS6s!yS\u!yS~!yS@s!yS1u!ySuEQ5T!yS~!yS~!yS~!yS6w!yS\y!yS~!yS@w!yS1y!ySuFQ5S!#y78!tu0!#LK'5^!#xZ$6Q!#Ig&Q!#xZ=5af1Q!#HY$R!#HY^Q!$qd$!#wW,!yVA!xLGc!$gx'!#IH'!s}C!#H,TR!#jV=SQ!#u/ld!zo1{!{Q/4^!#uB_!#k2@!s%%1!#E3%!$fE+4!$fE$3O3!#E$'f6O2!$Al$!#tW/!#tN&!u'$2f9!#tNS!#k36up!#t@%5oQ5q!$MC%2UB!#C_,;p+02\p+03?!$t>&!{~-GQ5R!{~0g00c9!%{o,!#F,$!&'k&!s4%!s?-Q2=!u?1g00cj!sf-g00dK!vN'!%vq$S6SO1!%w/'!sO$AQ4FQ1t!st$g00dd!%}A-6TO2!%__&g00eD!t,1ekS6U!td,!#HC$=Q6TO2Q6UQ6T!s?$!tt'g00fG!uV/6U!tf&!sb$!s4%6!#IG%6T!s?$!sb/n!sb0S!%vf&=!uP$!sM+gT!sM86!s=&!sP-h:S6Vg00hV!ui0WeQ6W!#c<6!#4U0!#Vb$5]!s/%g00ig!s-%jP!s-%k1!$&4%Q4}O3Q3k!#W1'S6X!#51&X!#51>2f!#W384!#W3$!$-X/!$-U|29!$-U/EO2S6Y!#4}'!s}V5eQ42!#5z%6Y!t4';!#<&/!#w`0!#6'kS!u%=4^!#6'm!#Z_+ZQ4a!$I>Q!#5q<B!$+/@!}6$29f!&$;&oQ10f2!#T3$!v~%!#yl,@Q63!#6-+!#fJ$2CO2S6[!#69-k!#S$$\!#645!#6-I!s+$!$'P$!$;m%J!#4q%V!s3+!$'K0Jp+03IO2S6]!#rY1JO!#Uq/6]!#zm1J!u1-6]!#zj1!sC$!sG$2?!&4[,!&4-++03I!tN'2!t>$!%+v,!tn-!sK$HO2!$>C8IO2O2ei2I2H!#iA$Ii2J2H4!s2$Ji2K2H3!s2$Ki2L2H2!s2$Li2M2H!y$%Mi2N2H!y:%Ni2O6__sat!#91$O!#97,HQ5Q!#B7B!$;T%0Q51!#3f86A!#3BE!#AnE!#@o|I!#3m=R!}jJ6Z!~Z$!}=V!}70S6^!}171Q2Cf!|f04!|f%5Q!|[,6\f7!|QH!|K0S6_!$yr&p!#?V0!$f-%!#?T'p!%?6%3?O8!zr%!yA-IQ5P!#O#06^Q!t%'!$EB$!t%/!$qL$!t%/1l!t%;JQ5O!$qME!$C`2!#m9'w!#m{+3i!#li,S6`!#;k&!s/=!#or46;!#=0,!sv1a!svE!t#569Q65!si+b!sE7?!sE+c!sE6!uf25]!#tE'd!s^+e!tM'!t-4!v=/!#pT$fO!#r:0!sY'!tK+!st/!#oV;!s$5!#zw+b!$%Gq!#>JEU!#;v'g!sVBcQ42Q40!#S''!tDX!%5&$!#4b,S!#?UF!#Ay\1fO2S6!$Db$4!#MK-!#X8eH!#5RF!#W1G5c!#W%;!$EYdS6i!~w91?!#@:/=O3S6j!s6&3!&Aq0!#O[$Y!#mx$!%t3&!s@%ff5!%6x$Q!#lU%<!#wJ$k!#lH+4!sI$6O2S6l!s9&6f7!$48&!#Ox7!#@vB!$EN/S6mf0Q1kQ2W!%Sq%!&9J+!s-%!#6P0[p+02gp!#lh&A!$k#&!#6Z,KQ5N!#7]1iQ!t5+Y!t5-2ebO1!s,$!t31W!t3ELQ5M!#7gB!#67L!#6dR65!#5Z%n!s:-?!s:&o!s:-d!s:&p!sk'!sW/f!#5i/!s@'!sf+!s[/!#5iV!#\ID!}2;g!#3<X!#\-&!#}N&!#4Y,R!#4Yz!#4N$!$VpP!#4N~!#4N3!%s7'!#4Ni!%'R=?Q6j!#3a%6Jf!$@='!#3t+4!#3Q$Q6LQ!#3j$!#3Z+Q1t!#3[_!%&x,kQ2[!%&`&2gl!~91V!~93!#\Q06VO4!s$A!$h@+!$g\%3ei2P4KDC!%9>$Pi2Q4KC!s4&!%i,$2n210100001012!s/$0!%9{$:i2R4KE!sT&R!sT+1!sT;S4KB!sT&S!sT'0!sT<T4KA!sT&T!sTEU3k!sS&U!sS%i2V1x!sX112V000i2W1!$tc$Wi2X5KCFc!s_%Xi2Y5KB!s5'Y!uGEZ5KA!sU'Z!trE[4k!sT'[!sT7!tn%!ti'\2G!s2%\i2]1G!s1$]i2^5KCFs!sl%^i2_5KB!s5'_!u$E`5KA!sU'`!u$Ea4k!sT'a!u$C!tz%!tu'b5KCFn!sa%bi2c5KB!s5'c!tuEd5KA!sU'd!tuEe4k!sT'e!tuQf5KDFt!#3<$fi2g5KC!s5'g!{eEh5KB!sU'h!tuEi5KA!sU'i!sUEj4k!sT'j!uLIi2k!u7$!v%%ki2l!to$!s5%l!w=Em!to$!sU%m!toEn4k!sT'n!w=Qo4F_gl!s`$oi2p4F_eb!s4$p!tsEq5F_ls!%P&$q!sUEr3Fc!#8^$ri2s3Fc!vp%s!u#+!xL<t3!}d't!v&C!tUEu3Fs!tU%ui2v3Fs!tU%v!tUEw3!}9'w!wYEx3Fn!t5%x!sSEy3Fn!tU%y!sSEz3!|q'z!v+e{4F_sh!s4${!sTE|2C!%60$|i2}2C!%+N$}!u%E~2C!#dp$~!t2D302C5pB0130!s~D312C4!sR$1!sRE22C!wV$32!sRE32C!wU$33!sRE42!#;5$34!wTd355F_res!su$5!sUE63Ft!uv%6i373Ft!uW%7!{1D383!#5#%38!uXE93!#3c%39!uYe:4F_lo!st$:!st=!#AV$f5f4O3ei3;3KF'pB213;i3<2HD!sf$<i3=2HK!s2$=i3>2HA!s2$!#R[$Bi3?1!s7%?o").
Qed.

Lemma KS_low : forall A k, 2147450880 <= A -> A + k <= (addr! (shad AddrAU.img_hi)) -> 0 <= k ->      (* [comment removed for export] *)
  disjoint_from (WfS sp t UB gq nodes store lst eb gl) A k.
Proof.
  ltac2:(KReplay.run1z (kr_t_ASF_store ()) [] "#&lGp%1p%2p%3p%4p%5p%6p'2p'3g0000S10Q10g000NS11g000jS12g001HS13Q!s%Lg004BS14Q!s%Lg001mS15O1O1S16O1!s$9S17O1S18!sF;!sN,9f1O2Q!u;$3eS1:f2!s7%2!u0@!t\%3!tq73!s+'!s%A!u8&;O1S1<O1S1=!th3>O1!s$KS1?!u;'2RS1@f2O2p,2KFg006Bg003JS1AQ1A!sJ%7oS1Bp,2rcO1p,2lo!sc$!s0$g009:S1Cp,2sp!u|'>O1S1DO1S1EO2S1FO2O2S1G!sv$Ag009WS1Hp,1tQ!sG%I!s=%:o!s:-J!tL%Q1Ep,1tO2S1K!s5$:!sJ-LQ!te+O2S1MO2S1NO2S1OO2S1PQ!u9'!wdC!s%54!s%R3Q!uf%Q!w49R!s=7!s$;S1Sp,3resO2S1T!uk'3res!u>L4!s2:!s%/!ty&S1U!tG,VO1!s$ES1WO2S1X!wC1YO2S1Z!xQ+<G!sB$p,2mb!u6$2mbp,3mszO2S1[O3S1\!sP%=_S1]Q10!sL'!u[I4!{x+^!s,%_!to/`!s1,a!{@$UBO3S1b!x}':!s9$!t8$!|Z$cO2S1dQ1[O2S1e!sL'[!uX1f!t~%30S1g!sF%!zX%!s2$L!u2$!{O%h!sg$!sJ+!x9%!s4$X!sL-i!sL15nod!sN+:!s6'!tq$VO1S1jO2S1k!sf-l!sc/store!sc-!s6$!vh1!xJ&S1mO1S1nO2S1o!su-pO2S1qO2S1rO2S1!z;$!},$uO2S1vO2S1w!|_-?g00>9S1x!si%1O2!s@$!x7%x!w8%1Q1:Q!sH+!t\$`O1S1yO2O3!}P-5O1p,2gq!sj&!s],UB!s@+S1z!st0g00?F!yg%Q1c!u9%{!uw&{!~Nd3Q!}iQO2!tP%|!s,%}!vG'H!x6,!x-$~!#4>Q!t\+!th+!{M$S20!t`D1S21!yl,S2!vz+k!{<023!tw+!yJ&nO2S24!sT&!sj$!ys&S25!sg$o!sg16O2S27O2S28O2S29O2S2:O2S2;!u|-3ctx!ul$UO1S2<O2S2=!t1-3ctxO2S2>!{#'!sV$!sN%?!t=1@O2S2AO2S2B!|O'!z6&p,3lstQ1@O3!s7%g00?cS2C!s?%O1Q1cO3!y{-!#6S&EO2S2D!sL&!sE0!sv$2Q1QO1S2EO2Q1XO2!{L&!s~-2EO3O2S2!#;/$2G!tg42eb!tf-!sa$2eb!t`32D!s=%!tQ/2ebQ!tH7!se%!tG'H!tG%I!tD$!tA&gl!tA&!t&,gl!#3%+2gl!t#,S2J!sh%KO2S2LO2S2MO2S2NO2S2OO2S2PO2S2QO2S2RO2S2Sg00A<S2Tg00BMS2Ug00Bm!~[$0O2S2Vg00CMS2W!s9%Q1Fp,2spO4Q2UQ2VQ!s?,2!{U1!s/23!{d1!{s+^O1S2X!{O'Y!{`3Z!s73[!}%4!st$!sO5\!tqB!tz24!tn9!ti'!s$?S2]!tc9!t%6!sD;!#;I$2!v+$!#;G%S2`O1S2aO1S2b!tL?c!wSN!tE2!uu4!tP%d!t==O1S2e!s1,f!t9-4Q!s@/g!tdK!wO83Q!xz3!s$3S2h!w<7!uQ;!uu/!yH%!u[@!s$/S2i!uB6!#F=%!tP-!x#'O1S2jO2S2k!sL713Q!#L+-S2lO2S2m!t0H!uK0!#JU'S2n!s1,oO2S2p!sc54Q!sL/qO2S2r!uLI!z:+S2sO2S2t!th84Q2a!uL/uO2S2v!uLN2!#Cq'!sg%wO2S2x!sV/!yH1!#<$0S2yO2S2z!t?6C!#DQ+=O1S2{O2S2|Q1d!sR6!#@~+!sp5!#>@+k!sB7!#<c%o!sB6!#9t$!#9}&!#9e+O2S2}!sV62eb!#9%+!#8q&O2S2~!sS7gl!#8U'1cO2S30O4g00CmS31Q2VO1O3!s$AS32f6f5O3f0Q1GQ2SQ1AQ1PQ2RQ2TQ32f:f9!sC%!#NG$IQ1O!sC,>f=O3pB1000f0!sC&1AQ1JQ1N!sL,BfA!sL/!sC$1AQ1KQ1M!sL,FfE!sL/!sC'1AQ1ZQ2Q!sL&JfI!t]%!s:$1AQ1wQ2P!sC&NfM!sC%!#Fb$\Q1v!sC,RfQ!t-/!sC$1AQ1bQ1u!sL,VfU!sL/!sC$1AQ1eQ1t!sL,ZfY!sL/!sC$1AQ1fQ1s!sL,^f]!sL/!sC$1AQ1hQ1r!sL,bfa!sL/!sC$1AQ1iQ1q!sL,ffe!sL/!sC$1AQ1lQ1p!sL,jfi!sL/!sC'1AQ1}Q2O!sL&nfm!vE%!s:$1AQ2;Q2N!sC&rfq!sC$!#D#%~Q2:!sC,vfu!t-/!sC$1AQ22Q29!sL,zfy!sL-!sC%1AQ23Q28!sL,~f}!sL/!sC$1AQ24Q27!sL+p+01Cp+01B!sR/!sI$1AQ25Q26!sR0Gp+01F!sR/!sI'1AQ2BQ2M!sR,Kp+01J!uc%B!sF$=Q2A!sI0Op+01N!su/!sI$1AQ2>Q2@!sR0Sp+01R!sR/!sI'1AQ2GQ2L!sR,Wp+01V!tI%!s@$1AQ2IQ2K!sI,[p+01Z!sI%IQ2Kg00DMS33!#Gk%!wc$!#XaU!s%;4!s%:3Q17!#6f'34!#6u-!s$QS35!#Iy/36!u6$!s8'!u@~!u@&!#aLC!s$CS37O2S38O2S39p-0!s%/Q10Q31g00E`S3:O1g00FLS3;Q!s3'lS3<Q10f!uq$=g00GJS3>Q10!sE$GhS3?g00HLS3@!s;'I7S3Ag00IVS3BQ3Bg00J6S3Cg00JVS3DQ!sQ&Q3AQ!sG$Q!sB$K:S3E!sB7f3O6S3FQ!s`9!s=<!sr94O6S3G!s[R5O6S3HQ!u1=^S3I!sB:LBS3J!#Ou$LmS3KQ10!#OZ$3Lg00MPS3Mg00N7S3N!sA$5O2S3OO4g00NZS3PO7!td;6O6S3QO7O7!sJ=7O6S3RO7O7g00O:S3SQ3BO1Q!t}9Q!tx$Q!ts&@O2S3TQ3MQ3OO4Q3PO7S3UO8g00O\!se,CO2S3Vg00P>f0f2g00Q0g00QJS3Wg00QjS3!#PK%!s6$RJf0f2O2Q3XO3dg00S6!t<%f1O3O4S3Yi204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123i244__p!s4%4i254__p2!s4$5i264__p3!s4$6i274__p4!s4$7i284__p5!s4$8!|461Af!#4k$Af2Q1Af!#\1'Ef0O2f4!#Y{$f5O2!#RD%@!|B%Z!#6V$pB1123!s+$4!s+$5!s+$6!s+$7!s+$8f0Q2RQ1MQ1JQ1IQ1Gp,1tp,2KFO7i297__arith!um$9!t2%!#hl%3[ei2:1H!sA$:Q3[Q!#6o+!~R'!#D]&!s%42UQ3:g00SUS3\g00TAS3!#Wg%TjS3^!s1%USS3_Q!s%7g00V2S3`!#3r$aO1S3bO1S3cO1S3dO1S3eO1S3f!#6=$gQ!t'$Q!s~$!sg$`!s?%h!s9'`O2S3iO3S3jO3g00VQS3kO2Q31Q3:O1O3Q!#4N+W=S3l!s\$!s+/<Q10f6O2S3mf8g00W[S3n!zm$O4f2!sL08O2f4Q!sD+O4f1!sr67O2f3!sL,f8!s>&!}c$oO4O4S3pQ!#5n%Q3?!#4We:O6S3q!}_B!#39$!#T9%2S3r!}d$!}u$37O2!}l+sO7S3tQ!~\+!to:!t:>g00X9S3u!tE,2_O2S3v!#34&nO2S3wO3!tP$r!tH+x!tC_Q!t>/14Q1;!u]%y!tC'jO2S3z!tC2!t@m^O2S3{!s4'<O2S3|O3S3}!t>z!zq$~!uS'cO2S40!uS&}!t;n{!t0'aO2S41!|s$X\S42Q3~!t5K!{2P;O6S43!v#M2^O2S44!tu'WO2S45!xT2!v%iOQ3LO3S46!x@:!si?!s[&!tr%!#D4j!s%YmO1!s$uS47O2S48!w7'8!s$1Q3VQ3Y!#=;$!#=/$!#<~$!#<v&;4__x!s4%;i2<4__x!#<h$<i2=4__x!#<h$=i2>4__x!#<h$>i2?4__x6!s4$?i2@4__x7!s4$@i2A4__x8!s4$A!#=x$!#=p$S4!#;'B1Af8Q11f1Q3!uL$:O2S4;!#h]$f8!#4m$4<f2O2S4=!s=,jO2S4>f3!#i0&f6!#9$$!s6+8!}^&?Q1:f7f9O2S4@!#jJ'!sG%aO2f9O3Q1Af?!s],WO2f7!#>l':f7Q1EO2f8!t%/EO2Q47O2!#?&'!s+M!#?T&;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!#?~-S4Af0Q1TQ36!#[h&!#\4&!#uH$p,2UB!#|A&res!#L{+p,1tf1fHfQfqfufyp+01Ep+01IOB!#@D,L!uJ$S4Be!#@>%4Bg00YCS4C!$&=%p+01Qf1f0O5g00ZcS4D!x6+!#BV&@f0!vI$f!}4%5!#u^$S4E!sG'LQ1:!}OK!#P0>S4Fg00[=S4Gf0!u1&HO2S4I!wq%4GQ1Sf0O2S4J!#Bn$!tW%Ki2B1k!z_$BS4LO2Q!u<%4!#SW,bp+01a!#W|$0Q4K!uV&3Z!zj%!uO0M!uO04FQ4Gf1!t^&NO2S4O!t^/1O2S4P!t^'!t@,fp+01e!t@%!vg'!{E%f3!t>1Q!t>64!t>&RO2S4S!t>/4O2S4T!t>+!sa55!sa&UO2S4V!sa/5O2S4W!$$]%!tw+jp+01i!tw%!sp17!sp$O2S4X!sm/8O2S4Y!sm&!#F~-Q49Q!{;dVf_p+01@p+01Dp+01Hp!#Y3&W!{D+!{92[Z!{6-[f0O4Q!{//!zi&K!vK02<Q4H!~u'4GQ21f0O2!yn,O2S4Z!yk'[!yk,[!vX+20p+01o!yk+Z!t:$M!t::N!t:11!t:/!sy,4p+023!sy$!y-&!sp5R!sp14!sp0!sY9U!sY15!sY,!tI,8p+027!uD%!sh5Gf8!yn&\!sr18!sr-!s[59!s[&]!s[19!s['!tM,<p+02;!zE1!sj%;!zE&!sg/<!sg+!#N?4!s%5Q10!#LD&!#LB&Q3=!#JfZ!#Xp<!#X><!#W{:Q3Q!s@<R!#Z$h8O6S4^!s[<!#WGD21O2!#WD04_!t;;9O6S4`!#Dd$q!#Y%$!#Y/&!#Cq&U!#@aB!#?W-!s+$!#@3$!#@'$8i2C4__p!s:%Ci2D4__p!sB%Di2E4__p!#@G$E!x|?!#Vd%!#Va+f4Q1Af5!{%$Af6!{1&!~s%S4a!#?$$f8!zF%!zL&!#VrN!s+$C!s+$D!s+$Ef0Q2NQ29Q1~Q1}Q1wQ1ZQ1PQ1G!#60+2KFO:!#W-0!$1b'4b!#5Z'b!#W,SQ3\!#Uv&!#V#1eO2S4cQ3iO3O3Q!#Ug8Q!#T3E!#RdDx!#JwizO3S4d!#P9s~Q3yO3S4e!#Sp04f!t'g|Q!#Q$&4e!t$+g!u,i41O3Q42Q3|!t$+h!#PvY!#P[I{Q!#PE5S4i!uFf44!#PH%j!wM2k!#PKI!y/$!#MsY!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$!#M;/!}6B4;Q!#Lh'2Q1jO2!#Le&4@!#Cd$l!sD&9Q1cO2Q1:f8f:O2O2S4m!#L_+9!#L_$:O3S4n!#Lb-9!#Lb,S4o!s<,!#Le%S4p!t<$>!#La~!#La7!#DI4!#DA6!#CR$!#DE+!#5H$f1fifr!#D:+p!#uZ&fp+01j!#Lg/k!#?\%q!#5x'qQ4C!$BD,fy!#Lc$!#DU6!sf%!#K:&J!#6p+!vn%r!xS$BS4s!#DB+s!#@U+Cp+02B!#DB'r!#DB,!t#%!#J[&P!t#/!sf,Gp+02F!#D/-!s]%!#Iz&T!s]0!sF,!#I_&W!$JB,!s{+Kp+02J!#B:'kQ!#IG'Y!sU-!#B$F!#<3/!#B1~!#B1~!#B1L!#An<4`!sq<q!#6L>!s@:!#B/;<O6!#A{-!sK9=!sK/!#BJm!s+$C!s+$D!s+$Ei2F4__p9!s4$Fi2G5__p10!s5$Gi2H!s5$!#rs$H!yZH!#BgEf7!#\D%Af9!|]$a!#5d$!s$%f;!#Brm!s+$F!s+$G!s+$H!#C+%6Q24Q23Q22!#C57!#4|%2KFO=!#C51!$M,&4t!#4;'t!#C5mfO2S4u!#C5~!#C5&!#BkHwO3S4v!#BksvQ!#n=S!#C/D!#BOD!#AoD!#@sD!#@8Kv!#@8~!#@8Y!#>z$1Q1nO2f!#T0%!#?3$!#@F&4lQ4mQ4nQ4oQ!#??%<!#??~!#??B!#\Z=!#??3!}R$f1fxp+01Bp!#a^&!#?8$p+025p+029!#?B/o!#?B%w!~,+w!#?B$!$Xg&f|!#?B?o!#?B0!~}&!#?B$x!w]$BS4y!#?B+y!#=]+Rp+02Q!#?B'x!#?B0o!#?B0!t#+!sf,Vp+02U!#?B1o!#?B0!s],!sF,!#?B-!$ay&!s{+Zp+02Y!#?B'o!#?B0!sU'!#?BIQ!#?<~!#?<~!#?<8!#Ym=!#?<R4_!#YG%Q43!#>&-!#>+~E!s+$F!wvB!#=X=!#Y>%!#=X$Q4a!#Y6$f9!#=H-!#=Jif0Q2MQ2@Q2=Q2;!#=833ctx!#=6$;!#=60!$b2%4z!~,+z!zk3Q!#<w8!#<n$aO2S4{Q3jO3S4|!#<o;!$-b,!~H$}f1!$-e+!{F[GQ3s!#}5k!#`y$<O2O3S4~!#}=V~!#:^3!#:RK4!#9},Af2Q4:!#9a'1!tc$!#9r,2!s7$!#9Y6!#9504f0Q36!#8>-3ctxf1f{O5!xr,2?!#7v$50!xo'50Q4C!$h&'p+01@!#7w>2?!#7w/!yf%O2O2S5!#G-$BS52!#7u'5!#68,ap+02`!#7u&51!#7u/2?!#7u/!s}'!sd,ep+02d!#7s02?!#7s/!s[+!sD,!#7q,!sD%!sw,ip+02h!#7o&2?!#7o/!sS%g00]:!vm$!$w&%[p+02I!#p}8!$kz$2mbO2S5!$<t&4J!s9&!#9U&[!v\&f!~l'S54!vU'5!vU,5!tv,np+02m!vU+4!vU,!t4,P!t45O!t4-!ss+!s'%1!vd-!sj,T!sj5S!sj/!sS0W!sS5V!sS+!t=,6p+03!$X[$!sb,Y!sb4!#w$%!#px%f!x2-!#w$$9O2!sZ;]!sZ+!tD,:p+03!$Y\%!si';!si=Gf<!#q$,f!sH8=!sH/!t8,>p+03=!#>K'!sW-?!sW/g00^ZS56!$z:&!to$Ap+03@O2S57Q1FO2!%+j$sp!sB$!uy+!sW$57Q2[!sH$Q2\!sF+S58!sI1]!sI&c!sI-9!sI1f!sI&g!sI-:!sI1h!sI&i!sI-;!sI1k!sI&m!sI-<!sI1p!sI&r!sI-=!sI1!$~c%2v!sI->!sI1x!sI&z!sI-?!sI1|!sI%1d!sI-@!sI0!$bg'!sP&!ss/A!sP/!#[b,11Q1k!sN-B!sN2!#Cn&11Q1o!sN-C!sN1!$v:&1Q2}!sL-D!sL1!$u4%1Q2~!sK-E!sK2!$tU&30!sK-Fg00_5S5GO2S5HO2S5IO2S5JO2S5KO2S5LO2S5MO2S5NO2S5OO2S5PO2S5QO2S5RO2S5SO2S5TO2S5U!#F87Q!#M=1!#>W8cO2S5V!s:1bO2S5WQ4|!#T[?!$FT34O2S5Xf2!#>p+S5Y!$F~+o!$Fq-O4S5Z!#?7Z!#xZD35!#xZ%!$A?$;O2S5[!#>e'R!$?w\!tI?5[Q3MQ44!t6+!#?m?4Q3Mg00_QS5\!u%$!$El'!$HK$5]!#mh$5^!#ni'!#AyirO3S5_!$?S,?O2S5`!#nq&5a!t6'g00`4S5b!v%V!t,$!u1+Q4^!#V$&!#Uv]!#Ud@A!|s$5f3!$S<$!s7%f4!s2%1f5Q1Cf3Q1EO!#8+%!#C'$f3O2S5c!uz&d!#88'f3!{5%eQ1Cf5!s]&f9!#V,9!#UgB!#UU,!#8{+CO2Q38p,2l!%,Z,!sD+B!sI$f1p+03;p+03@!#|P&!#D-&6Q58Q5U!#QE\!|UE19!$&125!#]D+!y-;F!t$G2\!t$2O7!#O|I!xi&1Q19f0O2S5gQ1gf!#7-$\f1O2!wj-!#Ne'!#>#%:!vx+AO2S5hQ2[O2!s:+@O3!#H?%56Q59Q5T!vz\!vElc!vEa!v;/c!v;A5hQ2]!v+<:Q5S!v+~!v+Jg!v+mg!v+Ef!v+<;Q5R!v+~!v+Ji!v+mi!v+Eh!v+<<Q5Q!$AW0!#?]3g00`XS5i!#?N%!#?W'4{Q3iO3S5jO3Q5iQ3i!#@/'g00aD!s-&!%6J$SO2!sT&k!se'u!#@G0dO2S5lQ5WO3S5m!#@L'O2!#@P-S5n!#@S1!#X5$!s1$5X!#@42o!#6F^g00bVS5p!w|,1SO2S5qQ44!#m>$5]!#6Y'r!#=ve!#>t%!y-$u!tD,4FO2S5sQ!tX%44Q48O3O3!tI+!#peC!#>S+!{=^!#>pD!u;,!{I%jO2!tt+!uuK!s`%lO2!u}&!|,/!#?jXQ!#?O/!#QQ&3!#[5$S5u!#>q&!$q?$5vQ4!xS$wQ5d!#:G%3O2S5x!#?D+4f5O2S5yQ1:f6!u]%!#?y&6!u2$!$lo$!#nBRf0p+01Pp,1t!#?&+p!$~N&H!}q$!#;D$8S5z!}y%!s+$!#?5$=Q5P!~#=!|E-!{{E!{3E!z2~!z2ao!z2\q!z2{5uQ!yd%!yZ+!yQ+o!yQ1q!yQ[Q!x~6>Q5O!x~~!x~~!x~os!x~\u!x~~!x~;s!x~1u!x~o?Q5N!x~~!x~~!x~ow!x~\y!x~~!x~;w!x~1y!x~o@Q5M!x~=!s%%!#\d$!#D$'!#C8'5lQ5jO3S5{!#D$3Q!#Cf'!$2d'4cQ!#CV$!#CX7!#CU1!#\c3mO4O4!#Rm`!x8%[Q44O3S5|!y--!#B3&3~!#B3%S5!$v[g!s|%5qQ3~O3S5~Q3MQ!#]Z,!t$^!zU+40O3S60!t$$|!t$n[!$NZ'!#F\'!~&~!~&O!#_Q$!}H,{!~&L!vE%!#XW+61!$4j0!$4f^Q!|E511Q5eQ!$iN06!$s0/4!$ML'5f6!~C%!$MI&6!$MI$5O3!~i'!%u7$Q19!#^M$!#E]&6f7O2S62Q1Cf8!v+%!t>%?!sy%!#3'=!#37C!s+$!$4~%f0fC!$4Z'mb!$4_$!#]{+3f7p+02Xp+0!#p6$!#E{%<!#3x3AQ5L!#iaB!#i^15W!#P^'ig!s-%jP!s-%k1!#eC%Q4{O3Q3j!#ifD!#P9,!#P?'!%1f,!#PK0!#iVv5`!zF$y!zs+!sjW]Q42!#P-&!%-{'y!{r0Q!#h?F!}l-!}J^!#R`'63Q3R!$&qQ!|]/!#gG=!#xh$?f!%h-&]Q10f2!#Nt%!up$!#;]$!|#&1!$'O$?!|;+5cf4!$Vk$!{bL!#fs-!#tl%CO2Q1|!%rd-!%r7'!#Nm-2C!#Y[$8!{f4BQ5K!#B`G!#qT/!zP%f2Q5X!%9G$<Q10f3O2S6!#;_b!#:D+{!#Wv1!#:Ah3zO3S65!#<^6{!#Wk0!#9X~!#9X&6!$a^A!tw&!#Cdt!#V_'jO2!$'f$!#Cs0f6O2S66!#Cn'1j!#VA\fn!$E5'!#7I+eff!#V<-!zW4CQ5J!zWN!#6E-!z\&3!z\$!zMc~!zBwwO3S67!t$$}!z+~!z+T7!z+~!z+$n!z+4!yz/n!yz^_!$VL'!yz,VfW!yz@DQ5I!$$vT5l!#hC25WQ3h!#Jk,S68!s[34cQ5{!#>J3!#>L,!$$KD!#;W:!#=F\T!#;n'9!sVB[Q42Q40!y/+!tDX!$nI$!|Z-R!$#jG!uVWqQ!$%o/4^!|o~!|oN!~`+5[!#Tfk!s+$!$$^/S6:!$$a9g!#@9/@O3S6;!s6&3!&'E2f4!$o_$!%UK,!s@%Sf5!#@G$!}{36!}tZ!s+$!$$f/S6<f0Q1YQ2F!%4\%!%qV+!s-%!#@m/!$B,$g!~J-;!~J4EQ5H!#9F06:Q!t5+H!t5-2ebO1!s,$!t31W!t3EFQ5G!#JlH!#3$-5{!~u=!#W#,!#B9F!zV;9!$4iX!#T+&!#r`&!}r-Q!}r~!#W?0R!}r~!}r1!#T1-!#JNrgQ6!$A3$1Q5v!|c$4!|c14O2f6!#;`:cO!|j_!#JW,YQ2J!$`c&2gl!{H1V!{H3!$2?/g00h:O4!s$A!$FQ+!$Em%3ei2I4KDC!$O;$Ii2J4KC!s4&Jf1f0O2n210100001012!s/$0!$p$$:i2K4KE!sT&K!sT+1!sT;L4KB!sT&L!sT'0!sT<M4KA!sT&M!sTEN3k!sS&N!sS%i2O1x!sX112O000i2P1!$Rt$Pi2Q5KCFc!s_%Qi2R5KB!s5'R!uGES5KA!sU'S!trET4k!sT'T!sT7!tn%!ti'U2G!s2%Ui2V1G!s1$Vi2W5KCFs!sl%Wi2X5KB!s5'X!u$EY5KA!sU'Y!u$EZ4k!sT'Z!u$C!tz%!tu'[5KCFn!sa%[i2\5KB!s5'\!tuE]5KA!sU']!tuE^4k!sT'^!tuQ_5KDFt!#3>$_i2`5KC!s5'`!{eEa5KB!sU'a!tuEb5KA!sU'b!sUEc4k!sT'c!uLIi2d!u7$!v%%di2e!to$!s5%e!w=Ef!to$!sU%f!toEg4k!sT'g!w=Qh4F_gl!s`$hi2i4F_eb!s4$i!tsEj5F_lst!s5$j!sUEk3Fc!#8`$ki2l3Fc!vp%l!u#+!xL<m3!}d'm!v&C!tUEn3Fs!tU%ni2o3Fs!tU%o!tUEp3!}9'p!wYEq3Fn!t5%q!sSEr3Fn!tU%r!sSEs3!|q's!v+et4F_sh!s4$t!sTEu2C!$l5$ui2v2C!$lG$v!u%Ew2C!$ly$w!t2Ex2C!$mS$x!s~Ey2C!#?2$y!sREz2C!wV%z!sRE{2C!wU%{!sRE|2!#;5%|!wTe}5F_res!s5$}!sUE~3Ft!uv%~i303Ft!uW$30!{1D313!#5#%31!uXD323!#3c%32!uYd334F_lo!st$3!st=!#AV$f5f4O3ei343KF'pB2134i352HK!sf$5i362HB!s2$6i372HA!s2$!zU%Bi381!s7%8o").
Qed.

Lemma KS_hi : forall A k, sp <= A -> 0 <= k ->
  disjoint_from (WfS sp t UB gq nodes store lst eb gl) A k.
Proof.
  ltac2:(KReplay.run1z (kr_t_ASF_store ()) [] "#&vop%1p%2p%3p%4p%5p%6p'2p'3g0000S10Q10g000NS11p,2spf1O2Q11g002RS12f1O2S13p,2KFg006Bg003JS14Q14!sM%7oS15p,2rcO1p,2lo!sf$!s0$g009:S16!t#$g000jS17g001HS18Q!s%Cg001mS19O1O1S1:O1S1;O1S1<O1!s$/S1=O1S1>O1S1?O2S1@O2O2S1A!tp$4g009WS1Bp,1tQ!sG%C!s=%:o!s:-D!uF%Q1?p,1tO2S1E!uU%3eS1F!sO-GQ!ud+O2S1HO2S1IO2S1JO2S1KQ!v8'Q17Q!u[F!ud/4BS1LQ!s%Q8Q!up%M!v31!v9'N!s=7!s$;S1Op,3resO2S1P!u:$F!s7%!uCLL!s2:!s%/!ty&S1Q!tG,RO1!s$ES1SO2S1T!wH/O2S1U!xX+<G!s?$p,2mb!u3$2mbp,3mszO2S1VO3S1W!sP%=_S1XQ10!sL'!uXILQ!zM'YO1S1ZO1S1[!to/\!s1,]O2p,2UBO3S1^!y&'F!s9$!t;$!{2$_O2S1`Q1VO2S1a!sL'V!yz1b!u%%30S1c!sF%!zb%!s2$G!u5$!v#%d!sg$!sJ+!x9%!s4$T!sL-e!sL15nod!sN+F!s6'!tq$RO1S1fO2S1g!sf-h!sc/store!sc-!s6$!vk1!xJ&S1iO1S1jO2S1k!su-lO2S1mO2S1nO2S1oO2S1pO2S1qO2S1rO2S1s!|dL!{{+!|88LQ1=O1!s$Kg00>9S1t!tz%!wP$u!tT$!yN%t!xL%1Q1FQ!sK+!tn$\!zW$3S1v!u'-9O1p,2g!uK$w!x}+!sm,!sC+x!sw0g00?F!{%%Q!yD%yO2S1z!w9&z!#3mR!v57!#3'Q{O2!s$'S1|!wa'B!yP,!yH$}!#5]Q!x$5!|g$S1~O!tbE20!{-,S21!tI'g!|V022!tw+!zd&jO2S23!sT&!sj$!{5&S2!sg%k!sg15O2S26O2S27O2S28O2S29O2S2:!u|-3ctx!ul$QO1S2;O2S2<!t1-3ctxO2S2=!|A'!sV$!sN%>!t=1?O2S2@O2S2A!}i'!z<&p,3lstQ12O3!s7%g00?cS2B!s?%O1Q1_O3O2!y~+!#7m&!sy$C!sL&2S2D!sH/!sy$7Q1MO1S2EO2Q1TO2!{U&!t%-2EO3!xm&2F!tg42eb!tf-!s^$2eb!t`32C!s=%2S2G!tQ-2ebQ!tH7!sh%!tG/H!tD$!tA&gl!tA&!t&,glO2S2I!t#+gl!t#,!sh%JO2S2KO2S2LO2S2MO2S2NO2S2OO2S2PO2S2QO2S2Rg00A<S2Sg00BMS2Tg00Bm!~a$0O2S2Ug00CMS2V!s9%Q1@p,2spO4Q2TQ2UQ!s?,7!{U1!s/28!{d1!{s+YO1S2W!{O'X!{`3Y!s73Z!}%4!st$!sO5[!tqB!tz2L!tn9!ti'!s$?S2\!tc9!t%6!sD;!#<f$2]O1S2^!s}'_O1S2`O1S2a!tL?b!wSN!tE2!uu4!tP%c!t==O1S2d!s1,!#;S-LQ!s@/f!tdK!wO88Q!xz3!s$3S2g!w<7!uQ;!uu/!yH%!u[@!s$/S2h!uB6!#G\%!tP-!x#'!#55$i!sI7!tU,!x_&j!t5/kO2S2l!t:H!uU0!#JQ'S2m!tQ/n!s`5LQ!sI,S2oO2S2p!uSIa!t$/q!tb8LQ2`!uF/rO2S2s!uFN2_!se,!t7%t!sS/!yI2!#<%/S2uO2S2v!t<66!#El+<!s|%wQ1`!sO6!#A&+x!sD4!#>>+g!sB7!#<a%k!sB6!#9o$!#9x&!#9`+O2S2!t672eb!#8|+!#8l&O2S2y!sS7gl!#8P'1_O2S2zO4g00CmS2{Q2UO1O3!s$AS2|f5f4O3f0Q1AQ2RQ14Q1KQ2QQ2SQ2|f9f8!sC%!#Od$CQ1J!sC,=f<O3pB1000f0!sC&14Q1DQ1I!sL,Af@!sL/!sC$14Q1EQ1H!sL,EfD!sL/!sC'14Q1UQ2P!sL&IfH!t]%!s:$14Q1sQ2O!sC&MfL!sC%!#Gz$WQ1r!sC,QfP!t-/!sC$14Q1^Q1q!sL,UfT!sL/!sC$14Q1aQ1p!sL,YfX!sL/!sC$14Q1bQ1o!sL,]f\!sL/!sC$14Q1dQ1n!sL,af`!sL/!sC$14Q1eQ1m!sL,efd!sL/!sC$14Q1hQ1l!sL,ifh!sL/!sC'14Q1|Q2N!sL&mfl!vE%!s:$14Q2:Q2M!sC&qfp!sC$!#C}%}Q29!sC,uft!t-/!sC$14Q21Q28!sL,yfx!sL-!sC%14Q22Q27!sL,}f|!sL/!sC$14Q23Q26!sL+p+01Bp+01A!sR/!sI$14Q24Q25!sR0Fp+01E!sR/!sI'14Q2AQ2L!sR,Jp+01I!uc%A!sF$<Q2@!sI0Np+01M!su/!sI$14Q2=Q2?!sR0Rp+01Q!sR/!sI'14Q2FQ2K!sR,Vp+01U!tI%!s@$14Q2HQ2J!sI,Zp+01Y!sI%HQ2Jg00DMS2}!#Gi%!wc$!#Y~S!s%=L!s%:!sA>!s%-!#:g-!s$1S2!#7N'S30!sL;!s$ES31!#J^/3!#P1$!s8'!v#~!v#&LQ2!#NkE!s$CS33O2S34O2S35p-0!s%/Q10Q2{g00E`S36O1g00FLS37Q!s3'lS38Q10f!uv$9g00GJS3:Q10!sE$GhS3;g00HLS3<!s;'I7S3=g00IVS3>Q3>g00J6S3?g00JVS3@Q!sQ&Q3=Q!sG$Q!sB$K:S3A!sB7f3O6S3BQ!s`9!s=<!sr94O6S3C!s[R5O6S3DQ!u1=^S3E!sB:LBS3F!#P_$LmS3GQ10!#PD$3Hg00MPS3Ig00N7S3J!sA$9O2S3KO4g00NZS3LO7!td;6O6S3MO7O7!sJ=7O6S3NO7O7g00O:S3OQ3>O1Q!t}9Q!tx$Q!ts&2O2S3PQ3IQ3KO4Q3LO7S3QO8g00O\!se,!uB$Rg00P>f0f2g00Q0g00QJS3Sg00QjS3!#Q2%!s6$RJf0f2O2Q3TO3dg00S6!t<%f1O3O4S3Ui204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123i244__p!s4%4i254__p2!s4$5i264__p3!s4$6i274__p4!s4$7i284__p5!s4$8!|4614f!#5W$4f2Q14f!#R{&1?f0O2f4!#Rd$f5O2O2Q1!#78%pB1123!s+$4!s+$5!s+$6!s+$7!s+$8f0Q2QQ1HQ1DQ1CQ1Ap,1tp,2KFO7i297__arith!uc$9!t@$2!#jp%3Vei2:1H!sA$:Q3VQ!#7Q+!~H'!#E?&!s%42TQ36g00SUS3Wg00TAS3!#XG%TjS3Y!s1%USS3ZQ!s%7g00V2S3!#\B$3\O1S3]O1S3^O1S3_O1S3`O1S3a!#68$bQ!t'$Q!s~$!sg$[O1O2!s6'[O2S3cO3S3dO3g00VQS3eO2Q2{Q36O1O3Q!#4A+W=S3f!s\$!s+/8Q10f6O2S3gf8g00W[S3h!z`$O4f2!sL08O2S3if4Q!sG+O4f1!su67O2S3jf3!sO,S3kf8!sD&5O2S3lO4O4S3mQ!#5j%Q3;!#4Se:O6S3n!}[B!#35$!#Tw%2S3o!}`$!}q$33O2!}h+pO7S3qQ!~X+!to:!t:>g00X9S3r!tE,2^O2S3s!#30&jO2S3tO3!tP$o!tH+u!tC_Q!t>/1LQ1:!u]%v!tC'fO2S3w!tC2!t@mYO2S3x!s4';O2S3yO3S3z!t>y2!vb${!uS'_O2S3|!uS&z!t;nx!t0']O2S3}!||$X\S3~Q3{!t5K!{2P;O6S40!v#N]O2S41!tu'SO2S42!xT2!v%iKQ3HO3S4!yX;!si?!s[&!tr%!#D5j!s%YiO1!s$uS44O2S45!w7'8!s$1Q3RQ3U!#=7$!#='$!#<z$!#<r&;4__x!s4%;i2<4__x!#<d$<i2=4__x!#<d$=i2>4__x!#<d$>i2?4__x6!s4$?i2@4__x7!s4$@i2A4__x8!s4$A!#=t$!#=l$S46!#;1A14f8Q11f1Q33O2S47O2S48!#i@$f8!#4m$49f2O2S4:!s=,fO2S4;f3!#w3&f6f8!#>$$!sJ,_O2Q1Ff7f9O2S4<!#k&'!sD%]O2f9O3Q14f?!sZ,!{9$=f7!#>h$!s<$7Q1?O2f8!t%/?O2Q44O2!#?0'!s+M!#?Z&;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!#@+-S4>f0Q1PQ32!#\P&!#\t&!#v1$p,2UB!#~D&res!#L|+p,1tf1fHfQfqfufyp+01E!#RL$B!#@J,G!uJ$S4?e!#@D%4?g00YCS4@!$+B%p+01Qf1f0O5g00ZcS4A!x6+!#BR&2f0!vI$f!}4%9O!$$G$4B!sG'GQ1F!}OK!#P1>S4Cg00[=S4Df0!u1&EO2S4F!wq%4DQ1Of0O2S4G!#Bt$!tW%Hi2B1k!z_$BS4IO2Q!u<%4I!#St+ap+01`!#Xd$0Q4H!uV'3!zj%!uO0J!uO04CQ4Df1!t^&KO2S4L!t^/1O2S4M!t^'!t@,ep+01d!t@%!vg'!{E%f3!t>1N!t>64!t>&OO2S4P!t>/!s=$Q!t>+!sa55!sa&RO2S4S!sa/5O2S4T!$&]%!tw+ip+01h!tw%!sp17!sp$O2S4U!sm/8O2S4!$'L&!#G+-Q46Q!{;dVf_p+01@p+01Dp+01Hp+01Sp+01W!{D+!{92[Z!{6-[f0O4Q!{//!zi&E!vK02;Q4E!~u'4DQ20f0O2!yn,O2S4W!yk'X!yk,X!vX,op+01n!yk+W!t:$J!t::K!t:11!t:/!sy+23p+022!sy$!y-&!sp5O!sp14!sp0!sY9R!sY15!sY,!tI,7p+026!uD%!sh5Df8!yn&Y!sr18!sr-!s[59!s[&Z!s[19!s['!tM,;p+02:!zE1!sj%;!zE&!sg/<!sg,!#NE3!s%5Q10!#LM&!#LK&Q39!#JfZ!#Xl<!#X:<!#Ww:Q3M!s@<N!#Y|h8O6S4[!s[<!#WCD20O2!#W@04\!t;;9O6S4]!#Dd$n!#X}$!#Y'&!#Cq&Q!#@aB!#?W-!s+$!#@3$!#@'$8i2C4__p!s:%Ci2D4__p!sB%Di2E4__p!#@G$E!x|?!#V`%!#V]+f4Q14f5!{%$4f6!{1&!~s%S4^!#?$$f8O!$2\'O!#VxP!s+$C!s+$D!s+$Ef0Q2MQ28Q1}Q1|Q1sQ1UQ1KQ1A!#60+2KFO:!#W40!$2H'4_!#5Z'_!#W3SQ3W!#U|&!#V,1`O2S4`Q3cO3O3Q!#Up8Q!#T3E!#RdDu!#JwiwO3S4a!#P9s{Q3vO3S4b!#Sp04c!t'gyQ!#Q$&4b!t$+d!u,j}O3Q3~Q3y!t$+e!#PvY!#P[IxQ!#PE5S4f!uFf41Q3H!#X<24g!#PHI!y+$!#MpY!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$!#M8/!}3B48Q!#Le'2Q1fO!#DC&Q4<!#Ca$h!sD&9!#L_'8f:O2O2S4i!#L_+9!#L_$:O3S4j!#Lb-9Q1SO2!#4]$S4k!s<,!#Lb%S4l!t<$;!#L^~!#L^7!#DF4!#D>6!#CO$!#DB+!#5E$f1fifr!#D7+p+01[p+01fp+01j!#Ld/g!#?Y%m!#5u'mQ4@!$C#,fy!#L`$!#DR6!sf%!#K7&G!#6m+!vn%n!xS$BS4o!#D?+o!#@R+Bp+02A!#D?'n!#D?,!t#%!#JX&M!t#/!sf,Fp+02E!#D+-!s]%!#Iw&Q!s]0!sF,!#I\&T!$L?,!s{+Jp+02I!#B7'gQ!#ID'!$Ln-!#A}F!#<0/!#B-~!#B-~!#B-L!#Ak<4]!sq<n!#6I>!s@:!#B+;<O6S4p!#A{-!sN9=O6S4q!#BMw!s+$C!s+$D!s+$Ei2F4__p9!s4$Fi2G5__p10!s5$Gi2H!s5$!#rr$H!y`H!#BjEf7!#\G%4f9!|c$^!#5j$!s$%f;!#Bum!s+$F!s+$G!s+$H!#C/%5Q23Q22Q21!#C87!#5&%2KFO=!#C81!$Mn&4r!#4A'r!#C8maO2S4s!#C8~!#C8&!#BnHtO3S4t!#BnssQ!#n@S!#C2D!#BRD!#ArD!#@vD!#@>Kt!#@>~!#@>Y!#?$$1!#f9%uf!#T6%!#?<$!#@O&4hQ4iQ4jQ4kQ!#?H%9!#?H~!#?HB!#\`=!#?H3!}U$f1fxp!$9C&b!#?A+p+025p+029!#?K/k!#?K%v!~0+v!#?K$!$YS&f|!#?K?k!#?K0!#3$%!#?K$w!w`$BS4x!#?K+x!#=f+Qp+02P!#?K'w!#?K0k!#?K0!t#+!sf,Up+02T!#?K1k!#?K0!s],!sF,!#?K-!$d#&!s{+Yp+02X!#?K'k!#?K0!sU+!#?KHQ!#?E~!#?E~!#?E8!#Ys=!#?ER4\!#YM%Q40!#>,-!#>/~E!s+$F!wvB!#=[=!#YD%!#=[$Q4^!#Y<$f9!#=K-!#=Mif0Q2LQ2?Q2<Q2:!#=;33ctx!#=9$;!#=90!$bv%4y!~,+y!zk3Q!#<z8!#<q$\O2Q3dO3S4z!#<o;!$-k,!~E${f1!$-k+!{C[CQ3p!#}8k!#`|$;O2O3S4|!#}@V|!#:^3!#:RK4!#9},4f2Q47!#9^'1!tc$!#9o,2!s7$!#9V6!#9204f0Q32!#8;-3ctxf1f{O5!xo,2>!#7s%}!xl+}Q4@!$hk'p+01@!#7t>2>!#7t/!yc%!#7r$~!#7r%50!#7r'50!#65+`p+02_!#7r'~!#7r/2>!#7r/!s}'!sd,dp+02c!#7p02>!#7p/!s[+!sD,!#7n,!sD%!sw,hp+02g!#7l&2>!#7l/!sS%g00]:!vm$!$y0%V!#Pm$4!v9:0!$uC%S5!$KY&4!$w[&!#9R&V!v\&b!~i'S52!vU'3!vU,3!tv,mp+02!$QZ%0Q52!vU,!t4,M!t45L!t4-!ss+31p+030!vd-!sj,Q!sj5P!sj/!sS0T!sS5S!sS+!t=,5p+03!$YF$!sb,V!sb4!#w'%!#p{%b!x2-!#w'$9O2!sZ;Z!sZ+!tD,9p+03!$ZG%!si';!si=Df<!#q',!sH9=!sH/!t8,=p+03<!#>H'!sW-?!sW/g00^ZS5!$|z'Fp+03@p+03?O2S55Q1@O2!%/q$sp!sB$!uy+!sW$55Q2Z!sH$Q2[!sF+S56!sI1\!sI&b!sI-7!sI1!$}W%2f!sI-8!sI1g!sI&h!sI-9!sI1i!sI&l!sI-:!sI1n!sI&!uE,S5;!sI1q!sI&s!sI-<!sI1!%%1%2v!sI-=!sI1w!sI%1`!sI->!sI0!$cR'!sP&x!sP-?!sP/!#[h,11Q1g!sN-@!sN2!#Ck&11Q1k!sN-A!sN1!$v{$!u9$!tD/B!sL12eb!sK&y!sK-C!sK2gl!sK&z!sK-Dg00_5S5EO2S5FO2S5GO2S5HO2S5IO2S5JO2S5KO2S5LO2S5MO2S5NO2S5OO2S5PO2S5QO2S5RO2S5SO2!#>;,!#Ek2!#=j$!#=[$f1Q4{!#=`E!#<z?!$Ax'!$DW$5T!#vw05U!#<w&g00`4S5V!#>U:5UO7!#<lY1f1!$1i$cf3Q11f2f1O2!#<X,!#<R4!}w+A!wN&!}t$!}q+!s<$?O4!#<a%54Q56Q5S!#XQB!#BI8^O2!s71]O2Q4zO3S5WO3S5X!#B_1S5Y!wv3!#Bh,3O2S5Z!$J~-f!#C104O2S5[f2!$Jv,5\O4S5]!#C9Z!#|_D3!xi$^!xi$!y#%:O2S5_!#Bj'MO7S5`!#r2Y!tO@5_Q3IQ41!t9+!#Cu?1Q3Ig00_QS5a!sd$TQ3HO3!#ra+5b!tsC!{8,Q!{3;N!vRG2[!$$31!#Y5&!#Y'W!#Xk=4Q11Q31f2!$?E$S5!%+-$1f3!$?T%f4Q16f2Q1?O!#@\%d!sE%!s2$eQ1cf8Q11Q2[f3!|f0!#XRH!#X:,!}+'B!|s$O2S5f!#;[$34p,2lo!#Fw-!}A&Bf1p+03;!}^%9!}H%!#Ft%54Q57Q5R!}NC!|_-!{lE!zeE!y:~!y:3b!y:~!y:-5cQ5dQ!xY/b!xYe5f!#@\$!xJ]8Q5Q!xJ~!xJ~!xJGf!xJ~!xJ@f!xJie!xJ`9Q5P!xJ~!xJ~!xJGh!xJ~!xJ@h!xJig!xJ`:Q5O!#\|9!xJ7!#@s-5Zf5Q3lO4f1Q!#@E$g!#Ev`rQ!#=}+!#>h/S5h!#?vv41!xg$x!#?vG3xQ3IQ!#?q%_!#?q2i!#^d_!#AO$!#HX,j!{Bd!vj+!{K%kO!$5Z&!{Mh!#rV$4!#r;6!#r/&?!#qs$S5k!#@Q%4f5!#@Q$5Q16f3!#@Q,l!sE%!s2$m!|-+1Ff4!u/$!|5X!#r+$4!|5,iO2!|28,1t!#@u&2k!|9@;Q5N!|9N!{tE!{<E!ynE!yAuo!yA~!yA05kQ5lQ!x`4o!x`kn!x`d<Q5M!x`~!x`~!x`Pr!x`~!x`Gr!x`kq!x`d=Q5L!x`~!x`~!x`Pu!x`~!x`Gu!x`kt!x`d>Q5K!x`C!s%%!#[y8_O2S5nQ5XO3S5o!#[f3p!#[f8kf7!#Aq&!#B'%[f2Q3gO4S5qO4S5r!#B%e3{Q3yO3S5s!#Yn1!#@9]!y`,|O3S5tQ3IQ5s!t$J!{Qg4]!#B&At!#B&1u!$4Z+!$4Ri4!y9<!{G%5f6O2S5v!$s8,2!$MG'6f7O2S5wO!#o]%!sT%Q11f6Q16f4!#AN'!sB%!si$cf;!t%'!sn$!%3'$!|J8!|PI!$4T-!|\-wO2!$4E'mb!|g92UB!#Jv$2p+02X!|j-<!|j4?Q5J!$0f>!vc:!|y44`Q5o!$>}3S5x!|k9!#jW/3Q3iO4f8!|}7!sO%jf6!%1x-O4!#eSv!#eH%!#K2&S5yQ3nO!%&AZ!$H~=p!s@<q!#g\X!~O'5_O3S5!%-t$!#3e$!%',$cO2!#gp&ZO2O3S5{!#MgG5{!sq$!%%p${!%3n'!$3:4!wKm!#O&$3!tnI3{!#OW+!$[/%!#OW,|!#6D_!#Q0%!#4S+}!#=xC!$Ms8>O6!w+Bz!t82~!#5es!$C90B!$7Z3!~RJ!#is'4O2S60!%%:$4f:Q14f;Q14f!%qb&1Ff!$]/%Ff7f8O2S6!#ya%61Q!%uZ-!#6_%6f!$1d$f7Q16f5!#Q/+6!#6u$!#6b&@Q11Q5v!#6[o!$D1/!s+$!%C92!#6y$!#{z/wQ1vQ1uQ34Q1y!%yg+!#769gq!%zI,!#[8'2C!#7@,A!#7@3@Q5I!#Ffo!#>sIwO3S63!#?uO!#GF~!#GF&6!#Xj~!#Xj4!$K_&!#GA5!sB'!#GAb!$&:+!yM9!$KK%!#GJ&4!#GJ?AQ5H!yD~!yD<tO3S64!yD~!yDZ4!yD~!yD/4u!y=<j!y=l!$0%%!y=:!$\$$!y=&1!#Ma@BQ5G!#Cu;!uU4!s%$!#Co2s!#Cx+!s/%5nQ5WO3O3S65!#D0&5x!$F9,!#M@E!#>h85yQ4]!ygFV!s{O!#<z@TQ3~Q3P!#<z&6!#=RB_!sV$|!y~+!tD<n!#Ca`!#Ul%EO2S67O3S68!#Cl,yQ42O3S69!#C\H!u&$67!#CT/!#Fd]!}>@9!#Gz/!x:F!#C<C!#BgD4pQ!#Az-!#PcmB!#Av2S6:!#ApE4Q60!#@p$!&1c+f2Q1!w{$;!s6&3!&1[+!$hs$!#QM&!xc%<Q!%Dj$SO2S6=O2!s\+!&1O+!#Be%1Q4=f6!#B<,7!%EC%f8Q16f6!#Qu/7!$-4$c!$xO$5w!%]k$!#B9=!#QtU!s+$!#B9/S6>!#55+!$=h&PQ2DQ34!$_L&!#5B4!%z|,!s-%!#B&+1[p+02g!#5R,@!#5R3CQ5F!#5R/Q6:Q!tW/!$>s%PQ2G!tVE2e!#Cv$eb!tT-W!tTEDQ5E!#7$N!#6}'65!#6Y%p!$Ul4!#x;&6!#x;'qO!#S&}!#>%+4[!#7E[66!#3[;!#\-A!#5R/{!#5R%?!#4},!#QOZ!%_mA6?!us0!#_3~!#_3,0Q!#^^-!#4{e!#Om6!#4rA!#O^&3O2!#^I$cQ6;!$vQ%1Q!#4J$6Q1S!#O=,f:!sA$=!%jD%!#O/&!#3t%>!#54%6!#^k$!#3{n!#3u5!~A-!$Ii$PQ2I!~A@!sP$!~7-V!~73?!~7/g00h:!#]/$!s$=!$RA+!$Q]%3ei2I4KDC!${3$Ii2J4KC!s4&J!$Gk$n210100001012!s/$0!${p$:i2K4KE!sT&K!sT+1!sT;L4KB!sT&L!sT'0!sT<M4KA!sT&M!sTEN3k!sS&N!sS%i2O1x!sX112O000i2P1!$^d$Pi2Q5KCFc!s_%Qi2R5KB!s5'R!uGES5KA!sU'S!trET4k!sT'T!sT7!tn%!ti'U2G!s2%Ui2V1G!s1$Vi2W5KCFs!sl%Wi2X5KB!s5'X!u$EY5KA!sU'Y!u$EZ4k!sT'Z!u$C!tz%!tu'[5KCFn!sa%[i2\5KB!s5'\!tuE]5KA!sU']!tuE^4k!sT'^!tuQ_5KDFt!#4g$_i2`5KC!s5'`!{eEa5KB!sU'a!tuEb5KA!sU'b!sUEc4k!sT'c!uLIi2d!u7$!v%%di2e!to$!s5%e!w=Ef!to$!sU%f!toEg4k!sT'g!w=Qh4F_gl!s`$hi2i4F_eb!s4$i!tsEj5F_lst!s5$j!sUEk3Fc!#:1$ki2l3Fc!vp%l!u#+!xL<m3!}d'm!v&C!tUEn3Fs!tU%ni2o3Fs!tU%o!tUEp3!}9'p!wYEq3Fn!t5%q!sSEr3Fn!tU%r!sSEs3!|q's!v+et4F_sh!s4$t!sTEu2C!$wz$ui2v2C!#gX$v!u%Ew2C!#?C$w!t2Ex2C!#?u$x!s~Ey2C!#@O$y!sREz2C!wV%z!sRE{2C!wU%{!sRE|2!#;5%|!wTe}5F_res!s5$}!sUE~3Ft!uv%~i303Ft!uW$30!{1D313!#5#%31!uXD323!#3c%32!uYd334F_lo!st$3!st=!#AV$f4f3O3ei343KF'pB2134i352HK!sf$5i362HA!s2$!yu%Bi371!s7%7o").
Qed.

Lemma KS_shad : forall A k, 2147446784 <= A -> A + k <= 17594333495296 -> 0 <= k ->      (* [comment removed for export] *)
  (A + k <= shad UB \/ shad UB + gq <= A) ->
  disjoint_from (WfS sp t UB gq nodes store lst eb gl) A k.
Proof.
  ltac2:(KReplay.run1z (kr_t_ASF_store ()) [] "#&fep%1p%2p%3p%4p%5p%6p'2p'3g0000S10Q10g000NS11g000jS12g001HS13Q!s%Cg004BS14Q!s%&3Q!s2,!s%Bg001mS15O1O1S16O1!s$9S17!s1,8!sL;O1S19f1O2Q!u;$3eS1:f2!s7%2Q!u?F!s%-4!s%R!s}J!u_&;O1S1<O1S1=!u73>O1S1?O1S1@!uX9A!s=7!s$;S1B!v,'2RS1Cf2O2g0030S1DQ11Q1:f4f3!s:$>9S1Ep,2UBO!va%Q1:Q!s8+p,2gqO2S1Ff4O2O2p,2KFg006Bg003JS1GQ1G!t7%7oS1Hp,2rc!s]$lo!st$!s0$g009:S1Ip,2sp!w[$!u`$JO2S1KO2O2S1L!sn$Gg009WS1Mp,1tQ!sG%N!s=%:o!s:-O!tD%Q1Jp,1tO2S1P!u0%!sJ-QQ!t]+O2S1RO2S1SO2S1TO2S1UQ!u1'Q1Bp,3resO2S1V!sm'3res!yUL4!s2:!s%/!xE&S1W!wk,XO1!s$ES1YO2S1Z!uE1[O2S1\!vS+<G!sB$p,2mb!u6$2mbp,3mszO2S1]O3S1^!sP%=_S1_Q10!sL'!u[I4!{&+`!s,%a!to/b!s1,c!y:$UBO3S1d!w#':!s9$!t8$!{d$eO2S1fQ1]O2S1g!sL']!uX1h!s>$!zm%]!xU%!s2$Q!u,$!yL%i!sJ1!x4%!s4$Z!sL-j!sL15nod!sN+:!s6'!tl$XO1S1kO2S1l!sf-m!sc/store!sc-!s6$!vc1!xE&S1nO1S1oO2S1p!su-!|^$rO2S1!z1$!z}$uO2S1vO2S1wO2S1x!z\-2!w_C!#6y:!s;%>O1!s$K!~U%mb!~g%GQ!y>&!~j'!~w+mbO!tf%!sP$O3!tx-5!#39'!s;'F!s]0g00?F!zW%Q1e!v-%y!vl&y!#7Uc3Q!#5}PO2!s$'S1z!w9'M!y$,!xx${!wOI!tb2!tk/!|:$S1|!t]D1S1}!z^,S1~!tI'l!|%020!tw+!z<&oO2S21!sT'}!ze,S2!vz%p!sg13O2S24O2S25O2S26O2S27O2S28!u|-3ctx!ul$WO1S29O2S2:!t1-3ctxO2S2;!{q'!sV$!sN%<!t=1=O2S2>O2S2?!}A'!yt&p,3lstQ1CO3!s7%g00?cS2@!s?%O1Q1eO3!yd,!#7@'JO2S2A!sL&!sE0!sv$2Q1@O1S2BO2Q1ZO2!{2&!s~-2BO!u|$C!xm$2D!tg42eb!tf-!sa$2eb!t`32A!s=%!tQ/2ebQ!tH7!se%!tG'E!tG%F!tD$!tA&gl!tA&!t&,gl!#3s+2gl!t#,S2G!sh%HO2S2IO2S2!v3$KO2S2LO2S2MO2S2NO2S2OO2S2Pg00A<S2Qg00BMS2Rg00Bm!~A$0O2S2Sg00CMS2T!s9%Q1Kp,2spO4Q2RQ2SQ!s?,2!{U1!s/23!{d1!{s+`O1S2U!{O&2V!{`22W!s73X!}%4!st$!sO5Y!tqB!tz24!tn9!ti'!s$?S2Z!tc9!t%6!sD;!#<6$2[O1S2\!s}']O1S2^O1S2_!tL?`!wSN!tE2!uu4!tP%a!t==O1S2!#=p+2c!t9-4Q!s@/d!tdK!wO83Q!xz3!s$3S2e!w<7!uQ;!uu/!yH%!u[@!s$/S2f!uB6!#E+%!tP-!x#'O1S2gO2S2h!sL713Q!#LJ-S2iO2S2j!t0H!uK0!#JL'S2k!s1,lO2S2m!sc54Q!sL/nO2S2o!uLI!z:+S2pO2S2q!th84Q2^!uL/rO2S2s!uLN2]!se,O1S2tO2S2u!sV/!yH2!#<$/S2vO2S2w!t?6I!#E>+=O1S2xO2S2yQ1!xC7!#@d+F!sD4!#>@+l!sB7!#<c%!#5p4!#9t&!#9}&!#9e+O2S2z!sV62eb!#9%+!#8q&O2S2{!sS7gl!#8U'1eO2S2|O4g00CmS2}Q2SO1O3!s$AS2~f7f6O3f0Q1LQ2PQ1GQ1UQ2OQ2QQ2~f;f:!sC%!#M6$NQ1T!sC,?f>O3pB1000f0!sC&1GQ1OQ1S!sL,CfB!sL/!sC$1GQ1PQ1R!sL,GfF!sL/!sC'1GQ1\Q2N!sL&KfJ!t]%!s:$1GQ1xQ2M!sC&OfN!sC%!#GT$^Q1w!sC,SfR!t-/!sC$1GQ1dQ1v!sL,WfV!sL/!sC$1GQ1gQ1u!sL,[fZ!sL/!sC$1GQ1hQ1t!sL,_f^!sL/!sC$1GQ1iQ1s!sL,cfb!sL/!sC$1GQ1jQ1r!sL,gff!sL/!sC$1GQ1mQ1q!sL,kfj!sL/!sC'1GQ1zQ2L!sL&ofn!vE%!s:$1GQ28Q2K!sC&sfr!sC$!#D#%{Q27!sC,wfv!t-/!sC$1GQ1~Q26!sL,{fz!sL/!sC$1GQ20Q25!sL+p+01@f~!sO-!sF%1GQ21Q24!sO0Dp+01C!sR/!sI$1GQ22Q23!sR0Hp+01G!sR/!sI'1GQ2?Q2J!sR,Lp+01K!uf%?!sF$:Q2>!sI0Pp+01O!su/!sI$1GQ2;Q2=!sR0Tp+01S!sR/!sI'1GQ2DQ2I!sR,Xp+01W!tI%!s@$1GQ2FQ2H!sI,\p+01[!sI%FQ2Hg00DMS30!#Gn%!w@$!#KLL!s%D!#;i0!#_D>!s$CS31!#Ie/3!#F-$!s8'!u%|!s%/7!tuE!s$CS33O2S34O2S35p-0!s%/Q10Q2}g00E`S36O1g00FLS37Q!s3'lS38Q10f!uv$9g00GJS3:Q10!sE$GhS3;g00HLS3<!s;'I7S3=g00IVS3>Q3>g00J6S3?g00JVS3@Q!sQ&Q3=Q!sG$Q!sB$K:S3A!sB7f3O6S3BQ!s`9!s=<!sr94O6S3C!s[R5O6S3DQ!u1=^S3E!sB:LBS3F!#Of$LmS3GQ10!#OK$3Hg00MPS3Ig00N7S3J!sA$5O2S3KO4g00NZS3LO7!td;6O6S3MO7O7!sJ=7O6S3NO7O7g00O:S3OQ3>O1Q!t}9Q!tx$Q!ts&CO2S3PQ3IQ3KO4Q3LO7S3QO8g00O\!se,?O2S3Rg00P>f0f2g00Q0g00QJS3Sg00QjS3T!#P<$!s6$RJf0f2O2Q3TO3dg00S6!t<%f1O3O4S3Ui204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123i244__p!s4%4i254__p2!s4$5i264__p3!s4$6i274__p4!s4$7i284__p5!s4$8!|461Gf!#4Y$Gf2Q1Gf!#[c'Jf0O2!#gk$O2f5O2!#R5%C!|B%V!#6D$pB1123!s+$4!s+$5!s+$6!s+$7!s+$8f0Q2OQ1RQ1OQ1NQ1Lp,1tp,2KFO7i297__arith!um$9!t2%!#gL%3Wei2:1H!sA$:Q3WQ!#6]+!~R'!#DN&!s%42RQ36g00SUS3Xg00TAS3Y!zp%TjS3Z!s1%USS3[Q!s%7g00V2S3\!#3r$]O1S3^O1S3_O1S3`O1S3aO1S3!#D-$3cQ!t'$Q!s~$!sg$\!s?%d!s9'\O2S3eO3S3fO3g00VQS3gO2Q2}Q36O1O3Q!#4N+W=S3h!s\$!s+/8Q10f6O2S3if8g00W[S3j!zm$O4f2!sL08O2f4Q!sD+O4f1!sr67O2f3!sL,f8!s>&!}c$kO4O4S3lQ!#5n%Q3;!#4We:O6S3m!}_B!#39$!#T&%2S3n!}d$!}u$33O2!}l+oO7S3pQ!~\+!to:!t:>g00X9S3q!tE,2!wn$r!#34&oO2S3sO3!tP$n!tH+t!tC_Q!t>/14Q1;!u]%u!tC'kO2S3v!tC2!t@m`O2S3w!s4'<O2S3xO3S3y!t>z!zq$z!uS'eO2S3{!uS&y!t;nw!t0'cO2S3|!|s$X\S3}Q3z!t5K!{2P;O6S3~!v#M2[O2S4!#:#'YO2S41!xT2!v%iKQ3HO3S42!x@:!si?!s[&!tr%!#D9j!s%YnO1!s$uS43O2S44!w7'8!s$1Q3RQ3U!#=;$!#=/$!#<~$!#<v&;4__x!s4%;i2<4__x!#<h$<i2=4__x!#<h$=i2>4__x!#<h$>i2?4__x6!s4$?i2@4__x7!s4$@i2A4__x8!s4$A!#=x$!#=p$S4!#;'B1Gf8Q11f1Q3!uL$6O2S47!#hN$f8!#4m$48f2O2S49!s=,kO2S4:f3!#hy&f6!#9$$!s6+8!}^%4;Q1:f7f9O2S4<!#j;'!sG%cO2f9O3Q1Gf?!s],YO2f7!#>l':f7Q1JO2f8!t%/JO2Q43O2!#?&'!s+M!#?T&;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!#?~-S4=f0Q1VQ32!#[Y&!#[}&!#u6$p,2UB!#|w&res!#M$+p,1tf1fHfQfqfufyp+01Ep+01IOB!#@D,Q!uJ$S4>e!#@>%4>g00YCS4?!$$u%p+01Qf1f0O5g00ZcS4@!x6+!#BV&Cf0!vI$f!}4%5!#uL$S4A!sG'QQ1:Q19g00[=S4Bf0!tE&CO2S4D!w,%4BQ1Bf0O2S4E!#B&$!sk%Fi2B1k!ys$BS4GO2Q!tP%4G!#R6+cp+01b!#W%$0Q4F!tj&3V!y~%!tc0H!tc2Q4Bf1!t^&IO2S4J!t^/1O2S4K!t^'!t@,gp+01f!t@%!u{'!zY%f3!t>1L!t>64!t>&MO2S4N!t>/4O2S4O!t>+!sa55!sa&PO2S4Q!sa/5O2S4R!$$T%!tw+kp+01j!tw%!sp17!sp$O2S4S!sm/8O2S4T!sm&!#F:-Q45Q!zOdVf_p+01@p!#Yz&Hp+01S!#Wa$!zX'!zM2[Z!zJ-[f0O4Q!zC/!y}&P!vK029Q4C!~1'4BQ1}f0O2!yn,O2S4U!yk'V!yk,V!vX+21p+020!yk+U!t:$H!t::I!t:11!t:/!sy,5p+024!sy$!y-&!sp5M!sp14!sp0!sY9P!sY15!sY,!tI,9p+028!uD%!sh5Bf8!yn&W!sr18!sr-!s[59!s[&X!s[19!s['!tM,=p+02<!zE1!sj%;!zE&!sg/<!sg+!#MS4!s%5Q10!#KX&!#KV&Q39!#IzZ!#X+<!#WR<!#W7:Q3M!s@<N!#Y<h8O6S4Y!s[<!#V[E}O2!#VX04Z!t;;9O6S4[!#Cx$m!#X=$!#XC&!#C,&Q!#?uB!#>k-!s+$!#?G$!#??$8i2C4__p!s:%Ci2D4__p!sB%Di2E4__p!#?[$E!x|?!#Ux%!#Uu+f4Q1Gf5!{%$Gf6!{1'!~s$S4\!#><$f8O!$0{'O2Q!#V-N!s+$C!s+$D!s+$Ef0Q2KQ26Q1{Q1zQ1xQ1\Q1UQ1L!#60+2KFO:!#VB0!$0g'4]!#5Z']!#VASQ3X!#U2&!#U;1aO2S4^Q3eO3O3Q!#T{8Q!#SGE!#QxDt!#J3ivO3S4_!#OMszQ3uO3S4`!#S+04a!t'gxQ!#P<&4`!t$+b!u,j|O3Q3}Q3x!t$+c!#P2Z!#OoHwQ!#OY5S4d!uFf40!#O\%e!wM2f!#O_I!y/$!#M/Y!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$!#LO/!}6B47Q!#K|'2Q1kO2!#Ky&4<!#Cd$g!sD&9Q1eO2Q1:f8f:O2O2S4h!#Ks+9!#Ks$:O3S4i!#Kv-9!#Kv,S4j!s<,!#Ky%S4k!t<$:!#Ku~!#Ku7!#DI4!#DA6!#CR$!#DE+!#5H$f1fifr!#D:+p+01[p+01f!#F>$!#K{-l!#?\%l!#5x'lQ4?!$AI,fy!#Kw$!#DU6!sf%!#K:&E!#6p+!vn%m!xS$BS4n!#DB+n!#@U+Dp+02C!#DB'm!#DB,!t#%!#J[&K!t#/!sf,Hp+02G!#D/-!s]%!#Iz&O!s]0!sF,!#I_&R!$J9,!s{+Lp+02K!#B:'lQ!#IG'T!sU-!#B$F!#<3/!#B1~!#B1~!#B1L!#An<4[!sq<m!#6L>!st:!#B/;<O6!#A{-!sK9=!sK/!#BJm!s+$C!s+$D!s+$Ei2F4__p9!s4$Fi2G5__p10!s5$Gi2H!s5$!#r/$H!yZH!#BgEf7!#[X%Gf9!|]$\!#5d$!s$%f;!#Brm!s+$F!s+$G!s+$H!#C+%3Q21Q20Q1~!#C57!#4|%2KFO=!#C51!$L2&4o!#4;'o!#C5mbO2S4p!#C5~!#C5&!#BkHsO3S4q!#BksrQ!#mQS!#C/D!#BOD!#AoD!#@sD!#@8Kq!#@8~!#@8Y!#>z$1Q1oO2f!#T0%!#?3$!#@F&4gQ4hQ4iQ4jQ!#??%8!#??~!#??B!#\Z=!#??3!}R$f1fxp+01Bp+01b!#?8+!#Z,'9!#?B/p!#?B%r!~,+r!#?B$!$Wl&f|!#?B?p!#?B0!~}&!#?B$s!w]$BS4t!#?B+t!#=]+Sp+02R!#?B's!#?B0p!#?B0!t#+!sf,Wp+02V!#?B1p!#?B0!s],!sF,!#?B-!$ap&!s{+[p+02Z!#?B'p!#?B0!sU'!#?BIQ!#?<~!#?<~!#?<8!#Ym=!#?<R4Z!#YG%Q3~!#>&-!#>+~E!s+$F!wvB!#=X=!#Y>%!#=X$Q4\!#Y6$f9!#=H-!#=Jif0Q2JQ2=Q2:Q28!#=833ctx!#=6$;!#=60!$a7%4u!~,+u!zk3Q!#<w8!#<n$]O2S4vQ3fO3S4w!#<o;!$,v,!~H$xf1!$,y+!{F[CQ3o!#|IkG!uZ$9O2O3S4y!#|QVy!#:^3!#:RK4!#9},Gf2Q46!#9a'1!tc$!#9r,2!s7$!#9Y6!#9504f0Q32!#8>-3ctxf1f{O5!xr,2<!#7v%z!xo+zQ4?!$g/'p+01@!#7w>2<!#7w/!yf%!#7u${!#7u&|!#7u+|!#68+bp+02a!#7u'{!#7u/2<!#7u/!s}'!sd,fp+02e!#7s02<!#7s/!s[+!sD,!#7q,!sD%!sw,jp+02i!#7o&2<!#7o/!sS%g00]:!vm$!$vt%]p+02I!#p}8!$k#$2mbO2S4}!s9&4!$pR%!#9U']!v\&h!~l'S4~!vU&50!vU+50!tv,op+02n!vU+~!vU,!t4,K!t45J!t4-!ss+33p+032!vd-!sj,O!sj5N!sj/!sS0R!sS5Q!sS+!t=,7p+03!$W`$!sb,T!sb4!#w$%!#px%h!x2-!#w$$9O2!sZ;X!sZ+!tD,;p+03!$Xa%!si';!si=Bf<!#q$,h!sH8=!sH/!t8,?p+03>!#>K'!sW-?!sW/g00^ZS51!$z1&:p+03Bp+03AO2S52Q1KO2!%&V$sp!sB$!uy+!sW$52Q2X!sH$Q2Y!sF+S53!sI1Z!sI&`!sI-4!sI1c!sI&d!sI-5!sI1!${n%!}#$!sI'6!sI1h!sI&j!sI-7!sI1m!sI&o!sI-8!sI1q!sI&s!sI-9!sI1u!sI&w!sI-:!sI1!$z#&!t}/;!sI0!%/P2F!sP-<!sP/!#[b,11Q1l!sN-=!sN2!#Cn&11Q1!wx,S5>!sN1!$u?&1Q2z!sL-?!sL1!$t9%1Q2{!sK-@!sK2!$sZ&2|!sK-Ag00_5S5BO2S5CO2S5DO2S5EO2S5FO2S5GO2S5HO2S5IO2S5JO2S5KO2S5LO2S5MO2S5NO2S5OO2S5P!#F87Q!#M=1!#>W8_O2S5Q!s:1^O2S5RQ4w!#T[?!$Eh34O2S5Sf2!#>p+S5T!$F:+k!$F,-O4S5U!#?7Z!#xZD31!#xZ%!$@S$;O2S5V!#>e'N!$?3\!tI?5VQ3IQ40!t6+!#?m?0Q3Ig00_QS5W!u%$!$E$'!$G_$5X!#mh$5Y!#ni'!#AyinO3S5Z!$>g,!zD$[!#nq&5\!t6'g00`4S5]!v%V!t,$!u1+Q4Y!#V$&!#Uv]!#Ud@GQ11Q31f3!$RP$!s7%f4!s2%1f5Q1If3Q1JO!#8+%!#C'$f3O2S5^!uz&_!#88'f3!{5%`Q1If5!s]&f9!#V,9!#UgB!#UU,!#8{+DO2Q34p,2lo!#D+-!sD&C!sI$f1p!#;_&A!#|P&!#D-%51Q53Q5P!#QE\!|UE19O2S5a!$&405!#\}+!y1;B!t'G2Y!$'61O7!#P#I!xl&1Q19f0O2S5cQ1Df!#6d$Yf1O2!wm-!#Nh'!#>&%:!v{+!x`$dQ2XO2!s:+AO3!#HB%51Q54Q5O!v}\!vEl`!vEa!v;/`!v;A5dQ2Z!v+<5Q5N!v+~!v+Jd!v+md!v+Ec!v+<6Q5M!v+~!v+Jf!v+mf!v+Ee!v+<7Q5L!$AZ0!#?`3g00`XS5e!#?Q%!#?Z'4vQ3eO3S5fO3Q5eQ3e!#@2'g00aD!s-&!%5R$BO2!sT&g!se'p!#@J0`O2S5hQ5RO3S5i!#@O'O2!#@S-S5j!#@V1!#X8$!s1$5S!#@72k!#6I^g00bVS5l!t%$[Q40!#m6$5X!#6N'm!#=ne!#>l%!x{$!s7%aQ!tB%40Q44O3O3!t>+n!t>C!#>@+!{#^!#>]D!u0,!{3%gO2!tt+!ujK!s`%iO2!ur&!{o/!#?WXQ!#?</!#Q>&3!#Zz$S5o!#>^&!$p@$5!#hf$S5qQ5_!#:1%3O2S5r!#?1+4f5O2S5sQ1:f6!u]%!#?f&6!u2$!%T]%!#n/Qf0p+01Pp,1t!#>o+p+01G!$Jm&3A!#;-$8S5!$nW$!#>z-8Q5K!}i=!|/-!{eE!{$E!z2~!z2al!z2\n!z2{5oQ!yd%!yZ+!yQ+l!yQ1n!yQ[Q!x~69Q5J!x~~!x~~!x~op!x~\r!x~~!x~;p!x~1r!x~o:Q5I!x~~!x~~!x~ot!x~\v!x~~!x~;t!x~1v!x~o;Q5H!x~=!s%%!#\Q$!#Cj'!#Bz'5hQ5fO3S5u!#Cj3Q!#CP'!$2Q'4^Q!#C@$!#CB7!#C?1!#\P3iO4O4!#RZ`!x8%VQ40O3S5v!#B353z!#B3%S5w!y4+!#CK]!#DM'3zO3S5xQ3IQ!#]G,!t$^!zU,{O3S5y!t$$v!t$nV!$NG'!#FQ'!~&~!~&O!#_>$!}H,x!~&L!vE%!#XA,z!$4W0!$4S^Q!|E511Q5`Q!$i;06!$r1/4!$M9'5f6!~C%!$M6&6!$M6$5O3!~i'!%sU$Q19!#^:$!#E]&6f7O2S5{Q1If8!v+%!t>%;!sy%!#3'=!#37C!s+$!$4k%f0fC!$4G'mb!$4L$!#]h+3f7p+02Xp+02\!#E{,<!#3x3<Q5G!vF0!#So3!~`-8Q10!#HH$|O4S5}!#:2C!ym]!#Nx+~!}2J5V!#8Y3S60!{I+60!#Kmb!xR'0f1!$#k+5^f0!xS%!sE'1f2!$T5+5!#[T:!#K+2,2gq!%y\,+!#uZ%!x>$>!$$3'51Q5=Q5F!#>rG!#mS/!#Sq$f2Q5SO4f1Q5|!#7ga!#6L+w!#Ss1!#6IivO3S61!#8f6w!#Ss0!#5`~!#5`&!zDC!tw&!#?lt!#Rg'kO2!$#[$!#?{0f6O2S6!#?v+1k!#RI\fn!$A&'!#3Q+eff!#RD-!#3G3>Q5E!zMN!#[J,!zR'3!zR$!zMcx!zBwsO3S6!{D%w!z+~!z+T3!z+~!z+$o!z+4!yz/o!yz^_!$RA'!yz,VfW!yz@?Q5D!#|kT5h!#d525RQ3d!#Fs,S64!s[34^Q5u!#}#3!#G8,!#|@D!#;<:!#{4VXQ3}Q3P!#;S&65!sVBV!sV${!y/+!tDX!$j>$!|Z-N!#{_G!uVW[Q!#}d/4Y!|or60!#D}e!%8{&66!#{]9!%{l+f2Q1CO3S67!s6&3!%}F2f4!$j[$!%O[,!s@%Bf5!$k0$!}&35{!|{Y!s+$!#{b/S68f0Q1[Q2C!%/X%!%kW+!s-%p!#ck/[p+02g!}Q-;!}Q4@Q5C!#8M066Q!t5+E!t5-2ebO1!s,$!t31W!t3EAQ5B!~^C!}~%!~//5u!}|>!#F:Z65!$/XX!#O-'H!#Ad3M!|l~!#RA0N!#:]~!#:]/!#O3-!}0X!$,^=DQ6!$;W$1Q5p!|V$4!|V14O2f6!#:Z:e!#:ZZ!|W/!{E&G!$[R&2gl!{;1V!{;3!$,-/g00h:O4!s$A!$A@+!$@\%3ei2I4KDC!$j2$Ii2J4KC!s4&Jf1f0O2n210100001012!s/$0!$jo$:i2K4KE!sT&K!sT+1!sT;L4KB!sT&L!sT'0!sT<M4KA!sT&M!sTEN3k!sS&N!sS%i2O1x!sX112O000i2P1!$Mc$Pi2Q5KCFc!s_%Qi2R5KB!s5'R!uGES5KA!sU'S!trET4k!sT'T!sT7!tn%!ti'U2G!s2%Ui2V1G!s1$Vi2W5KCFs!sl%Wi2X5KB!s5'X!u$EY5KA!sU'Y!u$EZ4k!sT'Z!u$C!tz%!tu'[5KCFn!sa%[i2\5KB!s5'\!tuE]5KA!sU']!tuE^4k!sT'^!tuQ_5KDFt!#3>$_i2`5KC!s5'`!{eEa5KB!sU'a!tuEb5KA!sU'b!sUEc4k!sT'c!uLIi2d!u7$!v%%di2e!to$!s5%e!w=Ef!to$!sU%f!toEg4k!sT'g!w=Qh4F_gl!s`$hi2i4F_eb!s4$i!tsEj5F_lst!s5$j!sUEk3Fc!#8`$ki2l3Fc!vp%l!u#+!xL<m3!}d'm!v&C!tUEn3Fs!tU%ni2o3Fs!tU%o!tUEp3!}9'p!wYEq3Fn!t5%q!sSEr3Fn!tU%r!sSEs3!|q's!v+et4F_sh!s4$t!sTEu2C!$f|$ui2v2C!$g6$v!u%Ew2C!$gh$w!t2Ex2C!$hB$x!s~Ey2C!#?2$y!sREz2C!wV%z!sRE{2C!wU%{!sRE|2!#;5%|!wTe}5F_re!$r<$}!sUE~3Ft!uv%~i303Ft!uW$30!{1D313!#5#%31!uXD323!#3c%32!uYd334F_lo!st$3!st=!#AV$f6f5O3ei343KF'pB2134i352HD!sf$5i362HK!s2$6i372HB!s2$7i382HA!s2$!zm%Bi391!s7%9o").
Qed.

Lemma KS_ctx :
  (ctx + 65536 <= t \/ t + 4096 <= ctx) -> (ctx + 65536 <= res \/ res + 137439023104 <= ctx) ->
  (ctx + 65536 <= nodes \/ nodes + 1048576 <= ctx) -> (ctx + 65536 <= store \/ store + 8388608 <= ctx) ->
  (mb + msz <= ctx \/ ctx + 65536 <= mb) ->
  forall A k, ctx <= A -> A + k <= ctx + 65536 -> 0 <= k ->
  disjoint_from (WfS sp t UB gq nodes store lst eb gl) A k.
Proof.
  ltac2:(KReplay.run1z (kr_t_ASF_store ()) [] "#&}Mp%1p%2p%3p%4p%5p%6p'2p'3g0030S10g000NS11g003eS12p,3ctxg000jS13g001HS14Q!s%Og001mS15O1O1S16O1S17O1S18O1!s$/S19O1S1:O1S1;!s9'<O1S1=O2S1>p,1tO2Q11Q12p,1tQ13Q!sT%?O2S1@!tx%O2O2Q10!sM$>p,3res!s[,3res!s]$!u'H4BS1A!s:-A!sI1<!u/,B!u@1!s$9S1CO2S1D!tv85nod!tx/!s6%!tz$BO1S1EO2S1F!sa9store!sa-!s6$!u]1!to&S1GO1S1HO2S1I!ss52p,2mbp,3mszO2S1J!sI'!t9'2mbO2O2g0000S1KQ1KQ11!sK%f1!tP'f2!s2%>!s7$g002RS1Lf2O2p,2KFg006Bg003JS1MQ1M!sJ%7oS1Np,2rcO1p,2lo!sc$!s0$g009:S1Op,2spQ!x[%PO2O2S1Q!sf$Mg009WS1R!y+%!sG$S!s=%:o!s:-T!t<%Q1?!ya%S1U!s5$@Q!tI+O2S1VO2S1WO2S1XO2S1YQ!tu'!yPJ!s%-A!s%R;!yN9Z!s=7!s$;S1[!{]'S1\!u,$D!uW/O2S1]!vV+<G!s?$!xI$Q1JO3S1^!s@%=_S1_!xP$!y,%!utIAQ!~F'`O1S1aO1S1b!tk/c!s1,d!y$$UBO3S1e!w%'!s9%!t;$7O1S1fO2S1gQ1JO2S1h!sL'J!wy1i!s>$!{'%J!#3-,@!zq+S1j!sJ1!~w-D!sL-k!sL1!}M0F!sN-l!sK/!}7/I!sK-mO2S1nO2S1oO2S1pO2S1qO2S1rO2S1!wg$t!ytL!y8%!yk8!s;%9O1!s$KS1ug00>9S1v!t}%!}g$MQ!x_&v!w]%1Q12Q!sH+!tn$cO1S1wO2O3!u'-5!}i$g!uP$x!x6+!sm,!sC+y!sw0g00?F!#3s$Q!xU%zO2S1{!vg&{!|}d4Q!|HS|O2!s$'S1}!wa'R!#75+EO2S1~!~mR!x$5!{x$S20O!tbE21!zD,S22!tI'F!{g023!tw+!#8K%HO2S24!sT&!sj$!zc&S25!zf%!sg16O2S27O2S28O2S29O2S2:O2S2;!u|-3ctxQ1=O2S2<!t%-!#8r$S2=!t#$>!t#1>O2S2?O2S2@!|i'!y~&p,3lstQ1LO3!s7%g00?cS2A!s?%O1Q1fO3O!ui+!#=V'!st$B!sL&!sE0!sv$3Q1;O1S2CO2Q1DO2!{<&!s~-2CO3!xT&2D!td42eb!tc-!s^$2eb!t]32B!s=%!tN/2ebQ!tE7!se%!tD/E!tA$!t>&gl!t>&!t#,glO!#=f'2gl!s|,!se%FO2S2GO2S2!xV$IO2S2JO2S2KO2S2LO2S2MO2S2Ng00A<S2Og00BMS2Pg00Bm!~B$!sP$Qg00CMS2R!s9%Q1Pp,2spO4Q2PQ2QQ!s?,3!{61!s/24!{E1!{T+`O1S2S!{0'T!{A3U!s73V!|b4!st$!sO5W!tqB!tz2A!tn9!ti'!s$?S2X!tc9!t%6!sD;!#;X$2YO1S2!#4@%S2[O1S2\O1S2]!tL?^!wSN!tE2!uu4!tP%_!t==O1S2`!s1,a!t9-AQ!s@/b!tdK!wO84Q!xz3!s$3S2c!w<7!uQ;!uu/!yH%!u[@!s$/S2d!uB6!#K#+!tM'!x#'O1S2eO2S2f!sL7!tX,!xb&g!t8/hO2S2i!t=H!uX0!#M?'S2j!s1,kO2S2l!sc5AQ!sL/mO2S2n!uYI!zG+S2oO2S2p!th8AQ2\!uL/qO2S2r!uLN2[!se,O1S2sO2S2t!sV/!yU1!#;n0S2uO2S2v!t?6O!#Dj+8O1S2wO2S2xQ1g!sR6!#@r+y!sD4!#>-+F!sB7!#<Q%I!sB6!#9x$!#:%&!#9i+O2S2!t672eb!#90+!#8x&O2S2z!sS7gl!#8_'1fO2S2{O4g00CmS2|Q2QO1O3!s$AS2}f6f5O3f0Q1QQ2NQ1MQ1YQ2MQ2OQ2}f:f9!sC%!#Ld$SQ1X!sC,>f=O3pB1000f0!sC&1MQ1TQ1W!sL,BfA!sL/!sC$1MQ1UQ1V!sL,FfE!sL/!sC'1MQ1]Q2L!sL&JfI!t]%!s:$1MQ1tQ2K!sC&NfM!sC%!#Gj$^Q1s!sC,RfQ!t-/!sC$1MQ1eQ1r!sL,VfU!sL/!sC$1MQ1hQ1q!sL,ZfY!sL/!sC$1MQ1iQ1p!sL,^f]!sL/!sC$1MQ1jQ1o!sL,bfa!sL/!sC$1MQ1kQ1n!sL,ffe!sL/!sC$1MQ1lQ1m!sL,jfi!sL/!sC'1MQ1}Q2J!sL&nfm!vE%!s:$1MQ2;Q2I!sC&rfq!sC$!#Cm%~Q2:!sC,vfu!t-/!sC$1MQ22Q29!sL,zfy!sL-!sC%1MQ23Q28!sL,~f}!sL/!sC$1MQ24Q27!sL+p+01Cp+01B!sR/!sI$1MQ25Q26!sR0Gp+01F!sR/!sI'1MQ2@Q2H!sR,Kp+01J!uc%@!sF$<Q2?!sI0Op+01N!su/!sI$1MQ2=Q2>!sR0Sp+01R!sR/!sI'1MQ2DQ2G!sR,Wp+01V!tI%!s@$1MQ2EQ2F!sI,[p+01Z!sI%EQ2Fg00DMS2~!#Go%!wc$!#V~U!s%;A!s%:!sA>!s%-!#:s-!s$1S3!#7Q'S3!sJ:!s$G!#Ja/3!#G0$!s8'!u|~!u|&AQ3!#NXE!s$CS33O2O2S34p-0!s%/Q1KQ2|g00E`S35O1g00FLS36Q!s3'lS37Q1Kf!us$8g00GJS39Q1K!sE$GhS3:g00HLS3;!s;'I7S3<g00IVS3=Q3=g00J6S3>g00JVS3?Q!sQ&Q3<Q!sG$Q!sB$K:S3@!sB7f3O6S3AQ!s`9!s=<!sr94O6S3B!s[R5O6S3CQ!u1=^S3D!sB:LBS3E!#P_$LmS3FQ1K!#PD$3Gg00MPS3Hg00N7S3I!sA$5O2S3JO4g00NZS3KO7!td;6O6S3LO7O7!sJ=7O6S3MO7O7g00O:S3NQ3=O1Q!t}9Q!tx$Q!ts&LO2S3OQ3HQ3JO4Q3KO7S3PO8g00O\!se,>O2S3Qg00P>f0f2g00Q0g00QJS3Rg00QjS3S!#Q8$!s6$RJf0f2O2Q3SO3dg00S6!t<%f1O3O4S3Ti204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123i244__p!s4%4i254__p2!s4$5i264__p3!s4$6i274__p4!s4$7i284__p5!s4$8!|461Mf!#5Q$Mf2Q1Mf!#\c'?f0O2f4!#Rm$f5O2!#S4%L!|B%U!#7<$pB1123!s+$4!s+$5!s+$6!s+$7!s+$8f0Q2MQ1VQ1TQ1SQ1Qp,1tp,2KFO7i297__arith!um$9!t2%!#gc%3Vei2:1H!sA$:Q3VQ!#7U+!~R'!#EC&!s%42PQ35g00SUS3Wg00TAS3X!zp%TjS3Y!s1%USS3ZQ!s%7g00V2S3[!#3o$\O1S3]O1S3^O1S3_O1S3`O1S3aO1S3bO2S3cQ!t-$Q!t%$!sj$[!#6[$d!s9'[O2S3eO3S3fO3g00VQS3gO2Q2|Q35O1O3Q!#4Q+W=S3h!s\$!s+/7Q1Kf6O2S3if8g00W[S3j!zp$O4S3kf2!sO08O2S3lf4Q!sJ+O4f1!sx67O2S3mf3!sO,f8!sA&!}o$nO4O4S3oQ!#5z%Q3:!#4ce:O6S3p!}kB!#3E$!#U8%2S3q!}p$!~%$33O2!}x+rO7S3sQ!~h+!to:!t:>g00X9S3t!tE,2ZO2S3u!#3@&HO2S3vO3!tP$q!tH+w!tC_Q!t>/1AQ16!u]%x!tC'EO2S3y!tC2!t@m`O2S3z!s4'!xv${O3S3|!t>y2gO2S3}!uS'fO2S3~!uS&|!t;nz!t0'dO2S40!||$X\S41Q3}!t5K!{2P;O6S42!v#NYO2S43!tu'CO2S44O3S45!w?0!v+iJQ3GO3S46!xC:!si?!s[&!tu%!#DEj!s%YGO1!s$uS47O2S48!w7'8!s$1Q3QQ3T!#=J$!#=>$!#=5$!#=,&;4__x!s4%;i2<4__x!#<w$<i2=4__x!#<w$=i2>4__x!#<w$>i2?4__x6!s4$?i2@4__x7!s4$@i2A4__x8!s4$A!#>/$!#>#$S49!#;:A1Mf8Q11f1Q33O2S4:O2S4;!#i\$f8!#4p$4<f2O2S4=!s=,EO2S4>f3!#j/&f6f8!#>;$!sJ,fO2Q12f7f9O2S4?!#kC'!sD%dO2f9O3Q1Mf?!sZ,CO2f!v|$@!sp+7Q1?O2f8!t%/?O2Q47O2!#?9'!s+M!#?c&;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!#@5-S4Af0Q1\Q3!$'U'!#]%&!#v-$p,2UB!$'3&res!#M4+p,1tf1fHfQfqfufyp+01Ep+01IOB!#@S,@!uJ$S4Be!#@M%4Bg00YCS4C!$%g%p+01Qf1f0O5g00ZcS4D!x6+!#Be&Lf0!vI$f0!}4$5!$#E%4E!sG'@Q12!}OK!#P>>S4Fg00[=S4Gf0!u1&!yE$I!wq%4GQ1[f0O2S4!#~=%!tW%Ki2B1k!z_$BS4LO2Q!u<%4L!#T%+bp+01a!#Xq$KQ4!uV'3U!zj%!uO0M!uO04FQ4Gf1!t^&NO2S4O!t^/1O2S4P!t^'!t@,fp+01e!t@%!vg'!{E%f3!t>1Q!t>64!t>&RO2S4S!t>/4O2S4T!t>+!sa55!sa&UO2S4V!sa/5O2S4W!$%p%!tw+jp+01i!tw%!sp17!sp$O2S4X!sm/8O2S4Y!sm'!#G5,Q49Q!{;dVf_p+01@p+01Dp+01Hp!#Z$&W!{D+!{92[Z!{6-[f0O4Q!{//!zi&U!zo1=Q4H!#Jr&4GQ21f0O2!yn,O2S4Z!yk'[!yk,[!vX+20p+01o!yk+Z!t:$M!t::N!t:11!t:/!sy,4p+023!sy$!y-&!sp5R!sp14!sp0!sY9U!sY15!sY,!tI,8p+027!uD%!sh5Gf8!yn&\!sr18!sr-!s[59!s[&]!s[19!s['!tM,<p+02;!zE1!sj%;!zE&!sg/<!sg,!#NN3!s%5Q1K!#LP&!#LN&Q38!#JiZ!#Y#<!#XM<!#X2:Q3L!s@<M!#Z7h8O6S4^!s[<!#WVD21O2S4_!#WV04`!t>;9O6S4a!#Dg$p!#Y;$!#YA&!#Ct&P!#@dB!#?Z-!s+$!#@6$!#@-$8i2C4__p!s:%Ci2D4__p!sB%Di2E4__p!#@J$E!y#?!#Vv%!#Vs+f4Q1Mf5!{+$Mf6!{4&!~v%S4bf!zC$f8O!$2\'O2Q!#W+N!s+$C!s+$D!s+$Ef0Q2IQ29Q1~Q1}Q1tQ1]Q1YQ1Q!#63+2KFO:!#W@0!$2H'4c!#5]'c!#W?SQ3W!#V,&!#V61`O2S4dQ3eO3O3Q!#Uv8Q!#T9E!#RjDw!#JziyO3S4e!#P?s}Q3xO3S4f!#Sv04g!t'g{Q!#Q-&4f!t$+h!u,i40O3Q41Q3{!t$+i!#P|Y!#PaIzQ!#PK$j!#PK1S4k!uIf43!#PN%l!wP2m!#PQI!y2$!#MyY!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$!#MA/!}9B4;Q!#Ln'2Q1EO2!#Lk&4?!#Cj$n!sD&9!#Lh'8f:O2O2S4o!#Lh+9!#Lh$:O3S4p!#Lk-9!#U%%q!#4f$S4r!s?,!#Ln%S4s!t?$>!#Lj~!#Lj7!#DR4!#DJ6!#C[$!#DN+!#5N$f1fifr!#DC+p!#vX&fp+01j!#Lp/F!#?e%t!#5~'tQ4C!$C0,fy!#Ll$!#D^6!sf%!#KC&!$I^,!vn%u!xV$BS4v!#DK+v!#@^+Cp+02B!#DK'u!#DK,!t#%!#Jd&P!t#/!sf,Gp+02F!#D8-!s]%!#J'&T!s]0!sF,!#Ih&W!$K^,!s{+Kp+02J!#BC'FQ!#IP'Y!sU/!#B1E!#<9/!#B:~!#B:~!#B:L!#Aw<4a!sq<p!#6R>!s@:!#B5;<O6!#B%-!sK9=!sK/!#BPm!s+$C!s+$D!s+$Ei2F4__p9!s4$Fi2G5__p10!s5$Gi2H!s5$!#s3$H!yZH!#BmEf7!#\M%Mf9!|]$b!#5g$!s$%f;!#Bxm!s+$F!s+$G!s+$H!#C2%6Q24Q23Q22!#C;7!#4|%2KFO=!#C;1!$Mq&4w!#4;'w!#C;maO2S4x!#C;~!#C;&!#BqHvO3S4y!#BqsuQ!#nIS!#C5D!#BUD!#AuD!#@vD!#@;Ky!#@;~!#@;Y!#>z$1Q1HO2f!#T9%!#?3$!#@I&4nQ4oQ4pQ4rQ!#??%<!#??~!#??B!#\c=!#??3!}R$f1fxp+01Bp!#ag&!#?8$p+025p+029!#?B/I!#?B%z!~,+z!#?B$!$YS&f|!#?B?I!#?B0!~}&!#?B${!w]$BS4|!#?B+|!#=]+Rp+02Q!#?B'{!#?B0I!#?B0!t#+!sf,Vp+02U!#?B1I!#?B0!s],!sF,!#?B-!$cU&!s{+Zp+02Y!#?B'I!#?B0!sU+!#?BHQ!#?<~!#?<~!#?<8!#Yv=!#?<R4`!#YM%Q42!#>&-!#>+~E!s+$F!wvB!#=X=!#YD%!#=X$Q4b!#Y<$f9!#=H-!#=Jif0Q2HQ2>Q2<Q2;!#=833ctx!#=6$;!#=60!$b~%4}!~,+}!zk3Q!#<w8!#<n$\O2S4~Q3fO3S50!#<o1S5!{,-!$-t,2O2S52f1!$-t+!{I[BQ3r!#}Ak!#|Y$=O2S53O3S54!#}LU!s[%!#:d/!#:XK!w3-!yf$4:!#9g'1!tf$!#9x,2!s7$!#9_6!#9;04f0Q32!#8D-!$z/$f{O5!xx-!#Rj$S55!xu'55Q4C!$iL'p+01@!#7}?>!#7}/!$|'&O2S5!|r%BS57!#7{'57!#6>+ap+02`!#7{&56!#7{0>!#7{/!$}&'!sd+ep+02d!#7y1>!#7y/!$}_+!sD+!#7w,!$}Z%!sw+ip+02h!#7u'>!#7u/!sS%g00]:!vm$!$xh&p+02I!#q48!$lt$2mbO2S58!s9&4J!s9&!tb'J!v\&i!~r'S59!vU':!vU,:!tv,np+02m!vU+9!vU,!t4,P!t45O!t4-!ss+32p+031!vd-!sj,T!sj5S!sj/!sS0W!sS5V!sS+!t=,6p+03!$Y_$!sb,Y!sb4!#w7%\O2S5;!sm,!sV&GQ1[!#p_$!s]9!#q1%i!tG/:p+03!$Zc%!si';!si=Gf<!#q:,i!sH8=!sH/!t8,>p+03=!y]+!sW-?!sW/g00^ZS5<!%,;++03Ap+03@O2S5=Q1PO2!%'r$sp!sB$!uy+!sW$5=Q2!{3&2W!sF+S5>!sI1!{%&2^!sI-?!sI1a!sI&b!sI-@!sI1c!sI&d!sI-A!sI1f!sI&i!sI-B!sI1!$qs%!{#$!sI'C!sI1p!sI&r!sI-D!sI1!%$S%2v!sI-E!sI1!%0i&g!sI-F!sI0!$cn'!sP&y!sP-G!sP/!%$z3!sN,H!sN2!%$}0!sN,I!sN1!$wE&1Q2!tD/J!sL1!$vB%1Q2z!sK-K!sK2!$uf&2{!sK-Lg00_5S5MO2S5NO2S5OO2S5PO2S5QO2S5RO2S5SO2S5TO2S5UO2S5VO2S5WO2S5XO2S5YO2S5ZO2S5[!#FA4Q!#MF4!#>`8^O2S5\!s:1]O2S5]Q50!#Td?!$Fl34O2S5^f2Q3i!$G6-n!$F~-S5_O4S5`!#?8C!$>/J16O2S5aQ!#>R$bQ3HQ43!#kP&5c!#mvY!#Ri@!#U@$z!#?`'!tz@zQ3Hg00_QS5d!u,-!$pv%2S5e!#m\$5!#p~&!#AgkqO3S5gQ3HQ5b!v0+!#VS'g00`4S5i!t0U!sz&!t~'Q4^!#Uf&!#U\c!zy:11Q12f3!#D+%j!$<0$MQ11f5f6!|m$f6Q1Of3Q1?O!#7d%!#Bf$f3O2S5kQ12f5!se&lO2S5m!#7z'f3!zw%nQ1Of5!sg&f9!#Ux9!#UZH4f0!#8e-CO2p,2lo!#Cn2!sG+B!sL$p+01_p+03;p+03@!#|O&!#Cy&<Q5>Q5[!~H:!#IB4!}%%f1Q52O4S5o!}%`!$&H$5e!y^+p!zc`5!#{]$!$'?'5q!su+!zP;B!{]B!$+D$WO2!t$0!#IZ]1!$5$%S5rQ11!%Ca$S5sQ10f4!sD$Wf!z%$!#IWC!#>y'C!xZ$O2S5tQ2VO!%K#%!xj+`!#8o$5!xe4?Q5Z!xeE!xPE!w{E!wNl^!wNl5rQ!w;/^!w;M5tQ2X!w+M@Q5Y!w+~!w+wb!w+{b!w+Qa!w+MAQ5X!w+~!w+wd!w+{d!w+Qc!w+MBQ5WQ1!#D'<5]!s/&4~!#qS%S5u!#Cp%!sP2\!sP-d!sP%v!#DB1O3S5w!#DG7!#D=$!#D'+xf1!#D[%3O2O4S5y!xVD!$3C`5a!#9_1z!yMD!#AHVb!#;d1{!#C&F!#D$%!sa$a!yr+S5|!zvD!#B|D!t0,!{&%eO2O3!#F/H!s`2hO2!#u1%!{f1!#CtTQ!#CY40f1O2Q5jO2S5}Q11f4!#<T$~!#MX&lf4O2S6!#C2&4!$uc$61!$pH$S6!%Z_&5n!#Ci$2e!#D+,5!u4$!z%$!#CTMf0!#B|&1t!|n$!#C$'?p+03@p+03GO7S63!},%!}#$CQ5V!uV0!{w-!{Kg!zvF!yMwk!yM\m!yMy5}Q5~Q!xe5k!xe1m!xeUQ!x>0DQ5U!x>~!x>~!x>@o!x>\q!x>~!x>6o!x>1q!x>cEQ5T!x>~!x>~!x>@s!x>\u!x>~!x>6s!x>1u!x>cFQ5S!$`50!tT/!s%%!#^/8_O2S64Q5v!#]q'!sM14dQ5uO3S65!sE$S66!#@w-!yK,!#]Yf5eQ3~O3S67!xK-aQ43O3S6!#tS&!#A6_!sz,!$MS%!#@3'!#B5`!zL-3z!#_c$69!u#hz!zS0!#C4v68!t1$!#`NH69!#B~1!}|f!#a?$!}B,w!}|L!y?&!#FM'6:!$6I-!#_e^Q!|N5!#_%%!$Nh$5nO!$tI,4!$N_$3O3!~D$kQ!$t1$=O2S6;!#_w$8!$Oa$!#C@&7f8O2S6<f9!~f+9!#{|$7!~y%!sO'5f6O2S6=Q1Of7!v:%!sW'7!tY$f5O2S6>!$7%E!#3N7!s+$!#`;%!#Cq+!$6O%mb!$6T$!#_z-2Xp+02\!#D&'Ap+03D!$'0&!s+$!#N3$GQ5R!#kNE!#4K,g00`XS6?!$A424x!s/%g00ig!s-%jP!s-%k1!#g_%Q4dO3!#O5,d!%RH&Q6?Q3e!#5#'g00aD!s-&!%d-$[O2Q3e!sc+!%5n+!s%%!%tb&2!t[2Q4d!#Oz+4~!%Sa+Q3gO!#zQ%!#m<@!#bv/4Q3lO4f2Q3k!#mD3!s1%mf8!%5x-O4!#6p^g00bVS6@!t$$F!u~,!#kT$aO2S6A!#;W$!#mU'!#6we43!#5r%B!#6-,!tL$4FO2Q!t]%6AQ48!vi$!tFJ!#nrU!ui&u!#Wq%u!t9+!srV5eQ41!uC'!%7+'!#4s0!$PKR!#;sH5aO3S6C!vj-u!%1n&_O2O3S6D!#6EHD!si$!u/%|!%:L'!$9j4!#;a[6B!#7I'E!su`4!#C'0S6F!#9wf!#WP'6G!vHBC!#DR1S6HO!$I+z!#6,=!$+?'7!%/g+5lQ!$,P$!$'}$uf7!s3&_Q1Kf4!#9$%!%}I&f:!sO'2f4f5O2Q6<!sn%6<Q!%{E-!#F6%!#:f+4!#:='6=f7O2S6I!s]%!#W'&J!#:$d!s+$!$Iq/f0Q1xfPQ1z!%~v+!#s='gq!&#J,!#:K'fGfHp!$`4%!#:J%O>!#:E3HQ5Q!vz0!#Ly~!#Ly8!zw9!#^tLyO3S6K!#BwQ!{QDKQ!#L}y10Q!#]X-E!%Nw+!#M;%!#@a$L!#A8&!$Q5'!#]MX!$P3%!#]Q9EO7!#M^,IQ5P!x{~!x{~!x{+vO3S6M!x{sM!x{~!x{/H!x{/!xq/H!xq`!$`A$!xq:D!xq0JQ5O!#SQRc!#SF=xQ65!sB=!#Dy164!#FA,e!#D~$S6N!sf&S6O!si&6O!#T4-!#T8Q!#;o:!#A2\O!#<-'P!sVBa!sV$~!zW-!#A7[3z!#mF+e!#CG^!#[R2CO2S6QO3S6RQ3HQ4j!#A{G!uQ%6Q!#As/!#@z`_!#HNO!#B8D!#Ac,!#V>n!#IC$!#V>H!$~z$!uJ+!uL-!#B#jS6SQ!}h51!&7>+f2Q1LO3S6T!s6&3!&8m2!$4f%f2!s:/2!y/&U!sG&C!#4T$!sh&!&79+Q!$/P$5!#Ap%kQ12f6Q1=!sB&f7!#U_08!#UL$!#U]%4q!$Y+$Q!#A{fS6Vf0!$d;&3ctx!&#m,!s-%p!$6'/[!#|2'!#U/+G!#U/5KQ5N!#5x06SQ!t:82ebO1!s,$!t81W!t8JLQ5M!#72?!#6O4!#7/266!sK,6N!#6E%W!sC'W!#6E;!#}G%xf1Q5_O4!#6RY6P!$AIXl!#5+1!}6@!#4T$5!#4#,!#3}e!#>{'!#39C!#A'}c!txB5!#@uT!#aYf!#3c56!&Ui&61!$]N&!#30$4!#30%!~y-4O2Q5mQ11f6!~j-6;f8O2Q!%W'$0Q6IQ!#`cb!}G1p,2gl!}=1V!}=8!$A^/g00h:!#\]$!s$=!$U`+!$T|%3ei2I4KDC!$~[$Ii2J4KC!s4&Jf1f0O2n210100001012!s/$0!%#@$:i2K4KE!sT&K!sT+1!sT;L4KB!sT&L!sT'0!sT<M4KA!sT&M!sTEN3k!sS&N!sS%i2O1x!sX112O000i2P1!$b-$Pi2Q5KCFc!s_%Qi2R5KB!s5'R!uGES5KA!sU'S!trET4k!sT'T!sT7!tn%!ti'U2G!s2%Ui2V1G!s1$Vi2W5KCFs!sl%Wi2X5KB!s5'X!u$EY5KA!sU'Y!u$EZ4k!sT'Z!u$C!tz%!tu'[5KCFn!sa%[i2\5KB!s5'\!tuE]5KA!sU']!tuE^4k!sT'^!tuQ_5KDFt!#3M$_i2`5KC!s5'`!{eEa5KB!sU'a!tuEb5KA!sU'b!sUEc4k!sT'c!uLIi2d!u7$!v%%di2e!to$!s5%e!w=Ef!to$!sU%f!toEg4k!sT'g!w=Qh4F_gl!s`$hi2i4F_eb!s4$i!tsEj5F_lst!s5$j!sUEk3Fc!#8o$ki2l3Fc!vp%l!u#+!xL<m3!}d'm!v&C!tUEn3Fs!tU%ni2o3Fs!tU%o!tUEp3!}9'p!wYEq3Fn!t5%q!sSEr3Fn!tU%r!sSEs3!|q's!v+et4F_sh!s4$t!sTEu2C!${M$ui2v2C!${_$v!u%Ew2C!$rE$w!t2Ex2C!$|k$x!s~Ey2C!$}E$y!sREz2C!wV%z!sRE{2C!wU%{!sRE|2!#;5%|!wTe}5F_res!s5$}!sUE~3Ft!uv%~i303Ft!uW$30!{1D313!#5#%31!uXD323!#3c%32!uYd334F_lo!st$3!st=!#AV$f5f4O3ei343KF'pB2134i352HK!sf$5i362HB!s2$6i372HA!s2$!zU%Bi381!s7%8i392D!yl$39i3:2D!vT$3:i3;2D!vS%;i3<2D!v2%<i3=2D!ui%=o").
Qed.

Lemma KS_t :
  (t + 4096 <= res \/ res + 137439023104 <= t) -> (t + 4096 <= nodes \/ nodes + 1048576 <= t) -> (t + 4096 <= store \/ store + 8388608 <= t) ->
  forall A k, t <= A -> A + k <= t + 4096 -> 0 <= k ->
  (A + k <= t + 80 \/ t + 112 <= A) -> (A + k <= t + 2128 \/ t + 2132 <= A) -> (A + k <= t + 2784 \/ t + 2792 <= A) -> (A + k <= t + 2800 \/ t + 3169 <= A) ->
  disjoint_from (WfS sp t UB gq nodes store lst eb gl) A k.
Proof.
  ltac2:(KReplay.run1z (kr_t_ASF_store ()) [] "#'&wp%1p%2p%3p%4p%5p%6p'2p'3g0030S10g000NS11g003eS12p,1tg000jS13g001HS14Q!s%Cg001mS15O1O1S16O1S17O1S18O1!s$/S19O1S1:O1S1;O2S1<p,3resO2Q11Q12!s4%Q13Q!tBI4BS1=!s:-=!sU=!tB$>!tU'?!t`,@!tq1!s$9S1AO2S1Bp,1tO2O2Q10!u$$<p,5nod!u8/!s6%!u:$@O1S1CO2S1D!s_7store!s_-!s6$!us1!tk&S1EO1S1FO2S1G!sq'g0000S1HQ1HQ11p,1tf1!st'f2!s2%<!s7$g002RS1If!tO-2f4f3O2!tH$1t!w94!vh%!x>&JO1S1K!v&,LO2S1M!u0,!sf9=!sf+N!vg/OO2S1Pf4!v+/2f5f4!t[C=Q!ye,S1Q!s1,RO2S1S!t]:=Q!sQ/TO2S1Uf5!tK16f5!tK=!uC+=Q!uz'S1VO1S1WO1S1X!t',YO2S1Z!v5==Q1WO!v$-[O2S1\f6!t[17f6!v$@V!si,O1S1]O2S1^!tC4=!u87!s5/!wa&_O1S1`O1S1a!s7%b!t,1cO2S1df7O2O2p,2KFg006Bg003JS1eQ1e!yu%7oS1fp,2rcO1p,2lo!t_$!s0$g009:S1gp,2spQ!~U%hO2O2S1i!sf$eg009WS1j!u3%!sG$k!s=%:o!s:-l!t<%Q1;!{h%S1m!|Y%Q!tI+O2S1nO2S1oO2S1pO2S1qQ!tu'!#3]I!vE1!s%P>!vZ/!vb,r!s=7!s$;S1s!#5j&S1t!u,$B!uW/O2S1u!vV+<G!s?$p,2mb!xm$2mbp,3mszO2S1vO3S1w!sP%=_S1xQ1H!sL'!v+@a!t^/y!s1,z!xs$UBO3S1{!vt'!s9%!sv$7O1S1|O2S1}Q1vO2S1~!sL'v!wl020!s>$!{Z%v!x>%!x;%!tk$!u]$21!sJ1!#8w,B!sL-2!sL1!#75/D!sN-3!sK/!#6y-G!sK-4O2S25O2S26O2S27O2S28O2S29O2S2:O2S2;!ygL!}'+!y@5!s;%9O1!s$KS2<g00>9S2=!t}%1O!uo%!xB$!s;$UBO1Q12Q!sH+!tn$yO1S2>O2O3!u'-5!}\$gqO2S2?!x6+!sm,!sC+@!sw0g00?F!yu%Q!xU$2AO2S2B!vg%2B!|pd4Q!|;R2CO2!s$'S2D!wa'j!#<u+CO2S2E!~`R!wk/b!tUGF!z7,S2G!t<'D!{Z1H!tj+!#>$%FO2S2I!sT&!sj$!zV&S2J!zY%!sg1KO2S2LO2S2MO2S2NO2S2OO2S2P!uo-3ctx!u_$?O1S2QO2S2R!t1-3ctxO2S2S!xb%!sV&!sN%T!t=1UO2S2VO2S2W!|r'!z/&p,3lstQ1IO3!s7%g00?cS2X!s?%O1Q1|O3!z`&!#C_-;O2S2Y!sL&!sE0!sv$3Q1>O1S2ZO2Q1!ym$!{E%!s~,2ZO3!x]'[!td42eb!tc-!s^$2eb!t]32Y!s=%!tN/2ebQ!tE7!se%!tD/\!tA$!t>&gl!t>&!t#,gl!#<{+2gl!s|,!se%]O2S2^O2S2_O2S2`O2S2aO2S2bO2S2cO2S2dO2S2eg00A<S2fg00BMS2gg00BmQ1HQ1HO2S2hg00CMS2i!s9%Q1hp,2spO4Q2gQ2hQ!s?,!#?i1!s/2!{W/!{]/_O1S2j!{F'k!{W3l!s73m!#@:6=Q!sO5n!tqB!tz2=!tn9!ti'!s$?S2o!tc9!t%6X!sm?!vtO!t+2!u>5JO1S2q!t==O1S2!#5['S2!#L|-=Q!s@/t!tdK!vp84Q!xC3!s$3S2u!v]7!uQ;!uu/!xi%!u[@!s$/S2v!uB6MQ1P!s=6SQ1U!s=6ZQ1\!s=6^Q1d!s=6g!#@B+8O1S2wO2S2xQ1}!sR5!#<J+2@!sD4!#9^+D!sB7!#86%G!sB6!#5G$!#5P&!#58+O2S2y!sV62eb!#4W+!#4G&O2S2z!sS7gl!#4-'!#=?${O4g00CmS2|Q2hO1O3!s$AS2}f:f9O3f0Q1iQ2!#9U$qQ2dQ2fQ2}f>f=!sC%!#H/$kQ1p!sC,BfAO3pB1000f0!sC&1eQ1lQ1o!sL,FfE!sL/!sC$1eQ1mQ1n!sL,JfI!sL/!sC'1eQ1uQ2c!sL&NfM!t]%!s:$1eQ2;Q2b!sC&RfQ!sC$!#CB%wQ2:!sC,VfU!t-/!sC$1eQ1{Q29!sL,ZfY!sL/!sC$1eQ1~Q28!sL,^f]!sL/!sC$1eQ20Q27!sL,bfa!sL-!sC%1eQ21Q26!sL,ffe!sL/!sC$1eQ22Q25!sL,jfi!sL/!sC$1eQ23Q24!sL,nfm!sL/!sC'1eQ2DQ2a!sL&rfq!vE%!s:$1eQ2PQ2`!sC&vfu!sC%P!s@$EQ2O!sC,zfy!t-/!sC$1eQ2GQ2N!sL,~f}!sL/!sC$1eQ2HQ2M!sL+p+01Cp+01B!sR/!sI$1eQ2IQ2L!sR0Gp+01F!sR/!sI$1eQ2JQ2K!sR0Kp+01J!sR/!sI'1eQ2WQ2_!sR,Op+01N!ui%W!sF$RQ2V!sI0Sp+01R!su/!sI$1eQ2SQ2U!sR0Wp+01V!sR/!sI'1eQ2[Q2^!sR,[p+01Z!tI%!s@$1eQ2\Q2]!sI,_p+01^!sI%\Q2]g00DMS2~!#CD%Q1!#ROX!s%;=!s%:!sA>!s%/N!#8G;30!s1,!sJ:!s$G!#F6/3!#B]$!s8'!u|~!u|&=Q!u=,!s$]S33O2O2S34p-0!s%/Q1HQ2|g00E`S35O1g00FLS36Q!s3'lS37Q1Hf!us$8g00GJS39Q1H!sE$GhS3:g00HLS3;!s;'I7S3<g00IVS3=Q3=g00J6S3>g00JVS3?Q!sQ&Q3<Q!sG$Q!sB$K:S3@!sB7f3O6S3AQ!s`9!s=<!sr94O6S3B!s[R5O6S3CQ!u1=^S3D!sB:LBS3E!#L4$LmS3FQ1H!#Kq$3Gg00MPS3Hg00N7S3I!sA$5O2S3JO4g00NZS3KO7!td;6O6S3LO7O7!sJ=7O6S3MO7O7g00O:S3NQ3=O1Q!t}9Q!tx$Q!ts&IO2S3OQ3HQ3JO4Q3KO7S3PO8g00O\!se,>O2S3Qg00P>f0f2g00Q0g00QJS3Rg00QjS3S!#Le$!s6$RJf0f2O2Q3SO3dg00S6!t<%f1O3O4S3Ti204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123i244__p!s4%4i254__p2!s4$5i264__p3!s4$6i274__p4!s4$7i284__p5!s4$8!|461ef!#5Q$ef2Q1ef!#XA';f0O2!#hA$O2!#f|&1!uG%2S3U!#7<$pB1123!s+$4!s+$5!s+$6!s+$7!s+$8f0Q2dQ1nQ1lQ1kQ1ip,1tp,2KFO7i297__arith!um$9!t2%!#c4%3Vei2:1H!sA$:Q3VQ!#7U+!~R'!#Eu&!s%42gQ35g00SUS3Wg00TAS3X!zp%TjS3Y!s1%USS3ZQ!s%7g00V2S3[!#3o$\O1S3]O1S3^O1S3_O1S3`O1S3aO1S3bO2S3cQ!t-$Q!t%$!sj$[!#6[$d!s9'[O2S3eO3S3fO3g00VQS3gO2Q2|Q35O1O3Q!#4Q+W=S3h!s\$!s+/7Q1Hf6O2S3if8g00W[S3j!zp$O4S3kf2!sO08O2S3lf4Q!sJ+O4f1!sx67O2S3mf3!sO,f8!sA&!}o$nO4O4S3oQ!#5z%Q3:!#4ce:O6S3p!}kB!#3E$!#pg%2S3q!}p$!~%$33O2!}x+rO7S3sQ!~h+!to:!t:>g00X9S3t!tE-KO2S3u!#3@&FO2S3vO3!tP$q!tH+w!tC_Q!t>0=Q16!u]%x!tC'CO2S3y!tC2!t@m_O2S3z!s4'!xv${O3S3|!t>zNO2S3}!uS'|O2S3~!uS&|!t;nz!t0'zO2S40!||$X\S41Q3}!t5K!{2P;O6S42!v#NJO2S43!tu'AO2S44O3S45!w?0!v+iJQ3GO3S46!xC:!si?!s[&!tu%!#DEj!s%YEO1!s$uS47O2S48!w7'8!s$1Q3QQ3T!#=J$!#=>$!#=5$!#=,&;4__x!s4%;i2<4__x!#<w$<i2=4__x!#<w$=i2>4__x!#<w$>i2?4__x6!s4$?i2@4__x7!s4$@i2A4__x8!s4$A!#>/$!#>#$S49!#;:A1ef8Q11f1Q33O2S4:O2S4;!#e1$f8!#4p$4<f2O2S4=!s=,CO2S4>!$$j$!#}t%8!#>;$!sJ,|O2!#|Y$9O2S4?!#fp'!sD%zO2f9O3Q1ef?!sZ,AO2f!v|$@!sp+7!#DT$4Af8O2S4B!sS,!s=$CQ47O2!#?B'!s+M!#?l&;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!#@>-S4Df0Q1tQ3!$+~'!#]8&!#qm$p,2UB!#xt&res!#M=+!$+n$fHfQfqfufyp+01Ep+01IOB!#@\,<!uJ$S4Ee!#@V%4Eg00YCS4F!#}A%p+01Qf1f0O5g00ZcS4G!x?+!#Bn&If0!vc$f0!}=$5!#zw%4H!sG'<Q12!}XK!#PG>S4Ig00[=S4Jf0!u1&KO2S4L!x3%4JQ1sf0O2S4M!#C-$!tW%Ni2B1k!zh$BS4OO2Q!u<%4O!#T2+fp+01e!#\d$HQ4N!uV&3U!zs%!uO0P!uO04IQ4Jf1!t^&QO2S4R!t^/1O2S4S!t^'!t@,jp+01i!t@%!vg'!{N%f3!t>1T!t>64!t>&UO2S4V!t>/4O2S4W!t>+!sa55!sa&XO2S4Y!sa/5O2S4Z!#}W%!tw+np+01m!tw%!sp17!sp$O2S4[!sm/!|N$\!sm'!#G>,Q49Q!{;dVf_p+01@p+01Dp+01Hp!#Z]&W!{D+!{92[Z!{6-[f0O4Q!{//!zi&m!vK02QQ4K!#J{&4JQ2Ff0O2!yn,O2S4]!yk'^!yk,!#[B+24p+023!yk+]!t:$P!t::Q!t:11!t:/!sy,8p+027!sy$!y-&!sp5!y&$_!ss/4!ss0!s\9X!tN15!sY,!tL,<p+02;!uG%!sh5Jf8!yq&`!sr18!sr-!s[59!s[&a!s[19!s['!tM,@p+02?!zH1!sj%;!zH&!sg/<!sg,!#NZ3!s%5Q1H!#L\&!#LZ&Q38!#JuZ!#Y3<!#XY<!#X>:Q3L!s@<M!#ZCh8O6S4b!s[<!#WbD2FO2S4c!#Wb04d!t>;9O6S4e!#Ds$p!#YG$!#YM&!#D$&P!#@pB!#?f-!s+$!#@B$!#@:$8i2C4__p!s:%Ci2D4__p!sB%Di2E4__p!#@V$E!y#?!#W&%!#W#+f4Q1ef5!{+$ef6!{4&!~y%S4f!$;a$f8!#3$&!zO$!#W8N!s+$C!s+$D!s+$Ef0Q2`Q2NQ2EQ2DQ2;Q1uQ1qQ1i!#66+2KFO:!#WL0!$-?'4g!#5`'g!#WKSQ3W!#V9&!#VB1`O2S4hQ3eO3O3Q!#V&8Q!#TEE!#RvDw!#K-iyO3S4i!#PKs}Q3xO3S4j!#T&04k!t'g{Q!#Q:&4j!t$+l!u,i40O3Q41Q3{!t$+m!#Q0Y!#PmIzQ!#PW$n!#PW1S4o!uIf43!#PZ%p!wP2q!#P]I!y2$!#N,Y!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$!#MM/!}9B4;Q!#Lz'2Q1CO2!#Lw&4?!#Cm$r!sD&9!#Lt'8f:O2O2S4s!#Lt+9!#Lt$:O3S4t!#Lw-9!#U5%u!#4f$S4v!s?,;!#4v$S4w!t?$>!#Lm~!#Lm7!#DU4!#DM6!#C^$!#DQ+!#5N$f1fifr!#DF+p!#w/&fp+01j!#Ls/D!#?e%x!#5~'xQ4F!$>r,fy!#Lo$!#Da6!sf%!#KF&M!#6v+!vn%y!xV$BS4z!#DN+z!#@^+Gp+02F!#DN'y!#DN,!t#%!#Jg&S!t#/!sf,Kp+02J!#D;-!s]%!#J-&W!s]0!sF,!#Ik&Z!$GH,!s{+Op+02N!#BC'DQ!#IS'\!sU/!#B1E!#<9/!#B:~!#B:~!#B:L!#Aw<4e!sq<p!#6R>!s@:!#B5;<O6!#B%-!sK9=!sK/!#BPm!s+$C!s+$D!s+$Ei2F4__p9!s4$Fi2G5__p10!s5$Gi2H!s5$!#s?$H!yZH!#BmEf7!#\Y%ef9!|]$f!#5g$!s$%f;!#Bxm!s+$F!s+$G!s+$H!#C2%KQ2IQ2HQ2G!#C;7!#4|%2KFO=!#C;1!$Ih&4{!#4;'{!#C;maO2S4|!#C;~!#C;&!#BqHvO3S4}!#BqsuQ!#nUS!#C5D!#BUD!#AuD!#@vD!#@;K}!#@;~!#@;Y!#>z$1Q1FO2!$h+$!#?3&!#@I&4rQ4sQ4tQ4vQ!#??%<!#??~!#??B!#\f=!#??3!}R$f1fxp+01Bp+01b!#?8+p+025p+029!#?B/G!#?B%~!~,+~!#?B$!$UJ&f|!#?B?G!#?B0!~}&O2O2S5!#6F$BS51!#?B'51!#=]+Vp+02U!#?B&50!#?B0G!#?B0!t#+!sf,Zp+02Y!#?B1G!#?B0!s],!sF,!#?B-!$_?&!s{+^p+02]!#?B'G!#?B0!sU+!#?BHQ!#?<~!#?<~!#?<8!#Yv=!#?<R4d!#YM%Q42!#>&-!#>+~E!s+$F!wvB!#=X=!#YD%!#=X$Q4f!#Y<$f9!#=H-!#=Jif0Q2_Q2UQ2RQ2P!#=833ctx!#=6$;!#=60!$^m%52!~,'5!zk4Q!#<w8!#<n$\O2S53Q3fO3S54!#<o;!$-},!~H$5f1!$-}+!{F[BQ3r!#}Jk!#a&$QO2S56O3S57!#}UU!s[%!#:a/!#:UK!w0-!yc$4:!#9d'1!tf$!#9u,2!s7$!#9\6!#9804f0Q32!#8A-3ctxf1f{O5!xu,2T!#7y$58!xr+8Q4F!$dh'p+01@!#7z>2T!#7z/!yi%!#7x$9!#7x&:!#7x+:!#6;+ep+02d!#7x'9!#7x/2T!#7x/!s}'!sd,ip+02h!#7v02T!#7v/!s[+!sD,!#7t,!sD%!sw,mp+02l!#7r&2T!#7r/!sS%g00]:!vm$!$sl%vp+02I!#q48!$h`$2mbO2S5!$TJ$!vA%!s9$!#9X&v!v\%20!~o'S5<!vU'=!vU,=!tv+32p+031!vU+<!vU,!t4,S!t45R!t4-!ss,6p+035!vd-!sj,W!sj5V!sj/!sS0Z!sS5Y!sS+!t=,:p+03!$Yn$!sb,\!sb4!#w7%`O2S5>!sm,!sV&JQ1s!#p\$!s]9!#q-$20!tG/>p+03!$Zr%!si';!si=Jf<!#q7+!sp$!sH5=!sH/!t8,Bp+03A!#>Q'!sW-?!sW/g00^ZS5?!%%Q'p+03Ep+03DO2S5@Q1h!z<$p,2sp!sB$!uy+!sW$5@Q2m!z^%2n!sF+S5A!sI1!%$9$Q2!si,S5B!sI1!$yE%2t!sI-C!sI1u!sI&v!sI-D!sI0!%/W'P!sI-E!sI1!%-C&U!sI-F!sI1!%,6&\!sI-G!sI1!%+<&d!sI-H!t}1x!sI&}!sI-I!sI1!$c}&!uO&@!sP-J!sP/!$|a3!sN,K!sN2!$|d0!sN,L!sN1!$r{&1Q2y!sL-M!sL1!$qx%1Q2z!sK-N!sK2!$qD&2{!sK-Og00_5S5PO2S5QO2S5RO2S5SO2S5TO2S5UO2S5VO2S5WO2S5XO2S5YO2S5ZO2S5[O2S5\O2S5]O2S5^O!#>Q:!s%/!#>]8^O2S5_!s:1!s{$`Q54!#Ta?!$Fu34O2S5af2Q3i!$G?-n!$G/-S5bO4S5c!#?8C!$>8K6O2S5d!#kM$5eQ3HQ43!#kM&5f!#msY!#Rf@!#U=$z!#?`'!tz@zQ3Hg00_QS5g!u,-!%4o%2S5h!u2&i!#nZ'!#AgiqO3S5jQ3HQ5e!v0+!#Vr'g00`4S5l!t0U!sz&!t~'Q4b!#Uc&!#UYc!zy:11Q12f3!$:t$5m!z$%n!#8>$f5!%9e$1f6Q1g!sK&O!#Bi,f3O2S5oQ12f5!sh&pO2S5q!#7}'f3!sx%rQ1g!sJ&!#I{$!#UZ]4f0!#8h-GO2p,2lo!$2x0!sE+F!sJ$p+02kp+03;p+03D!#|M&!#Cz&?Q5AQ5^!$4L0!~@4g00`XS5s!~1&!~:+5`Q3dO3S5tO3S5uQ5sQ3e!~m+g00aDS5v!s1&mS5wQ!$&A%Q3eO3!sk&4|!s},53O3S5x!#3&'!w:$!#3-'S5y!#318!~h%f2Q5a!#3+$7Q1H!wj%zO4S5{!~y_g00bVS5|!tz$cQ3z!#_y$5h!{f+}!|kf!}i+~!~g$!s:%6Q!tE%3zQ48O3O!#43'60!tA`!||&~!su+1!suahQ!$/V/62!su+!~j]!#NZ%m!$V?'!vdB!sU%nO2!tZ0!#b1+!#3NRQ!#331!$6J$3!#NQ$S63Q11Q5mQ4_O2S64!s4$!~n$4!~J&S65!#3P$3O2S66!~w,4f5O2S67!#CN,!$`S$!#aZRf0!#`P$,1t!~N,ftfu!~H$!#>X$8S68!~P4BQ5]!~P=!|s-!|GE!{bE!ziE!z<E!ygoo!ygQp!ygy63Q64Q65Q!y0+67!#I+,!y#YQ!xZ6CQ5\!xZ~!xZ~!xZfs!xZQt!xZ~!xZ4!#N='!xZmDQ5[!xZ~!xZ~!xZfu!xZQv!xZ~!xZ4!#SN'!xZmEQ5Z!tE,!#mU3h!v>$5f1Q5zO4S69!x_D!wF]!#@N'!$b`$LO2!#@7'!#A0J!s`%OO2!#{5%!w\,S6:!y:+6:!wdO!w^-!#<i&0f1O2S6;!#d}$!tx$!#II'!tM$f!#\_%!sW'1!#>'$<!#JI%!sW/3!sW%1!x?0!x,2f0!#=3&E!#=8'AO4!x;%!x5$FQ5Y!x5=!w}~!w}4R!w}\T!w}8=!w},=!w}_!wt+R!wt1T!wt2!wk+R!wk1T!wkW@!wk0GQ5X!wk~!wkNY!wk\[!wk8>!wk,>!wkhY!wk1[!wk;Y!wk1[!wkW?!wk0HQ5W!wk~!wkN]!wk\c!wk8?!wk,?!wkh]!wk1c!wk;]!wk1c!wkW>!wk0IQ5V!#@0<!x%&!#b204hQ5u!#ai'!sB4!#bC/_O2S6@!#VM&3Q3eO3S6A!#bQ5!#bS,!#aoD!y1W!$NJ+zO3S6BQ3HQ5d!y+'5f!#_xg5hQ3~O3S6CQ3HQ6B!z3+!t$d43!$Rv'!#X7'!s}C5!$UA`5d!{`0S6D!#DKe!#dN$!|p+2w!}RL!vr%!t]-E!$9U-!#bt^Q!{Z5!#DY&f3O2Q5n!}+/!$R-%5f6O2S6FO!$w|,6!$R-$4O!#W3$r!s:&;O2S6G!sj$f7!$xq$!t,%FQ1gf7!u{%!t0'7!t0$!#W9$H!$9vE!#Ew7!s+$!#c0%f0!$9>'mb!#bo%UBp!#bo/Pp+02Xp+02\!#WR,!$,{%!s+$!#Fc$JQ5U!#nDE!#3>-!#c''!$Cz'!#b>&g00ig!s-%jP!s-%k1!#jP%Q4hO3Q5t!%U=$!#cN1Q5v!s+$w!t7$s!#cD0!%8Y+!s%%!%j7&2!#cd24hQ!#c_$!#cc9!#c`8!#cf/4Q3lO4f2Q3k!#os3!s1%mf8!%8X-O4!#oz_!#b[%F!un,!#m~$`O2S6I!#:H$!#p#'!~Z`!$]B%t!t>,4IO2!tO&6I!#d+0!t8D!#q6U!~}&<!#O|%u!t9+!srV5hQ41!uC'!%9Q&!%st$!s}Cp!u3Y!#8[&5dO3S6J!vj-u!wz&2qO2O3S6K!#5RHKQ!#S_+C!#S_'!$<'4:!#7>Z4p!#6V'L!yPa!#Af0S6M!#9+f!#lJ'6N!vHBJ!#C53OO!$KEz!%2u>!$-[&7!%24+5pQ5>O!$4t'<f7!s3&xQ1Hf4!#8L$!%{L'f!%`o$1Q67!s@$f8O2S6P!sq%6PQ!%yK-!#9e%4A!#9[$8!#9[/f7O2S6Q!s]%!%Ju$S6R!#9Od!s+$!$L5/f0Q2?p+01PQ2A!%}#+!#9k%gq!%}Q,!#9u-!%^\$Hp+02C!#9u,>!#9u3KQ5TQ!#9Y4!#8f+`Q6AO3S6S!#Et7!#u}+3Q3dO3O3S6T!#E^3S6U!#8I7!$%+$!$$r'6V!#Zj'W!#F-C!#BgC!#B:,!#L}ne!|K2X!#FCJyO3S6Y!#GJ/!#3m,!tZ:!}RDY!}R2O!#rgg6;Q5mO2S6ZQ11f4!#\A$[!{e&5pf4O2S6\!#B=%4!$UJ$!&;a-5r!#BL$]!sI&5!$Um'!#~[N!#N&%!$Ti&!#N2/!{<,HO7!#N<,LQ5S!uD0!z9-!yl~!ylE!y?MvO3S6^!y?s^!y?u6ZQ!y'%!xy/F!xy/!xo/F!xo^!$du$!xo:G!xo0MQ5R!#T,R|!#Sr2!#Sg+`!$dp%O3S6_!#FS%S6`!si&!s/+!sr/6T!#TyB6@Q6SO3S6a!#Tc5!#TgQ!ykAG!#F>O!#5g:!#DO\O!#5~'b!sVBd!sV$~!{W-!#DT[3zQ3G!$-@1!#EK`!#DU%ZO2S6cO3S6d!vv$n!#E@G!uQ%6c!#E8/!#3nC!#DaC!#D4,!#:~m!#Kl%!$<SH!%'d$!yu+!uL-!#DPjS6eQ!}v511Q1;!#Bo'!#Ct&3Q1IO3S6f!#D++!&7c-6Gf!&9O-f3!x>&g!#VQ%A!#4c$!sa&!&7_+Q!$-u$!#Vl+3!#;,'4Cf9!sG%4u!$]Y$Q!#D4fS6hf0!$hh,!&+R+!s-%!#Cp+!%Nl$[!#Ch+p+03J!#Vd5NQ5Q!#5l06eQ!t562ebO1!s,$!t33W!t3EOQ5P!#6y?!#5f'6_!#6G%i!#6G&i!#6'5!#6G56a!#6-@!#E-$!#Dw$bO4!#6;e!#cW+!#>6Y!%AaX!}>%!#4m,!#=s?!#4=$5!#3h,!t|D!#@x|5f!uQB5!#@jT!#bxf!#3L8!~+&6f!~x&5p!%67&!~x%5!~x&!~<$5qQ11f6!s['4BQ!%[[$0Q6QQ!#b:b!}C/p,2gl!}93V!}93!$F#/g00h:!#^P$!s$=!$Z&+!$YF%3ei2I4KDC!%&z$Ii2J4KC!s4&Jf1f0O2n210100001012!s/$0!$t?$:i2K4KE!sT&K!sT+1!sT;L4KB!sT&L!sT'0!sT<M4KA!sT&M!sTEN3k!sS&N!sS%i2O1x!sX112O000i2P1!$fP$Pi2Q5KCFc!s_%Qi2R5KB!s5'R!uGES5KA!sU'S!trET4k!sT'T!sT7!tn%!ti'U2G!s2%Ui2V1G!s1$Vi2W5KCFs!sl%Wi2X5KB!s5'X!u$EY5KA!sU'Y!u$EZ4k!sT'Z!u$C!tz%!tu'[5KCFn!sa%[i2\5KB!s5'\!tuE]5KA!sU']!tuE^4k!sT'^!tuQ_5KDFt!#3A$_i2`5KC!s5'`!{eEa5KB!sU'a!tuEb5KA!sU'b!sUEc4k!sT'c!uLIi2d!u7$!v%%di2e!to$!s5%e!w=Ef!to$!sU%f!toEg4k!sT'g!w=Qh4F_gl!s`$hi2i4F_eb!s4$i!tsEj5F_lst!s5$j!sUEk3Fc!#8c$ki2l3Fc!vp%l!u#+!xL<m3!}d'm!v&C!tUEn3Fs!tU%ni2o3Fs!tU%o!tUEp3!}9'p!wYEq3Fn!t5%q!sSEr3Fn!tU%r!sSEs3!|q's!v+et4F_sh!s4$t!sTEu2C!%#l$ui2v2C!%#~$v!u%Ew2C!%$X$w!t2Ex2C!%%2$x!s~Ey2C!%%d$y!sREz2C!wV%z!sRE{2C!wU%{!sRE|2!#;5%|!wTe}5F_res!s5$}!sUE~3Ft!uv%~i303Ft!uW$30!{1D313!#5#%31!uXD323!#3c%32!uYd334F_lo!st$3!st=!#AV$f9f8O3ei343KF'pB2134i352E!uk$35i362E!uj%6i372E!uI%7i382E!u$%8i392HK!s2$9i3:2HB!s2$:i3;2HA!s2$!#Ez$Bi3<1!s7%<i3=2D!t#%=i3>2D!t#%>i3?2D!t#%?o").
Qed.

Lemma KS_res :
  (t + 4096 <= res \/ res + 137439023104 <= t) -> (nodes + 1048576 <= res \/ res + 137439023104 <= nodes) ->
  (store + 8388608 <= res \/ res + 137439023104 <= store) ->
  forall A k, res <= A -> A + k <= res + 137439023104 -> 0 <= k ->
  (A + k <= lst \/ lst + 8192 <= A) -> (A + k <= eb \/ eb + 8192 <= A) -> (A + k <= gl \/ gl + 8 <= A) ->
  disjoint_from (WfS sp t UB gq nodes store lst eb gl) A k.
Proof.
  ltac2:(KReplay.run1z (kr_t_ASF_store ()) [] "#&knp%1p%2p%3p%4p%5p%6p'2p'3g0030S10g000NS11g003eS12p,1tg000jS13g001HS14Q!s%Cg001mS15O1O1S16O1S17O1S18O1!s$/S19O1S1:O1S1;O2S1<p,3resO2Q11Q12!s4%Q13Q!tBI4BS1=!s:-=!sU=!tB$>!tU'?!t`,@!tq1!s$9S1AO2S1Bp,1tO2O2Q10!u$'5nod!u&&@O1S1CO2S1D!uN0B!sL'!sa3store!ue1!t]&S1EO1S1FO2S1G!ss4!s^$O2O2g0000S1HQ1HQ11!sN%f1!vm'f2!s2%B!s7$g002RS1If!tS/f4f3O2p,3lst!wL-lst!te$>O1S1JO2S1Kf4!u40f5f4O2p,2eb!s^,2ebQ!sU%Lf5!sU16f5!sU$gl!sU-gl!t4$!yA$MO2S1Nf6O2!sN$KFg006Bg003JS1OQ1O!u9%7oS1Pp,2rcO1p,2lo!su$!s0$g009:S1Qp,2spQ!yw%RO2O2S1S!sf$Og009WS1Tp,1t!sG&U!s=%:o!s:-V!t<%Q1;!x^%S1W!s5$<Q!tI+O2S1XO2S1YO2S1ZO2S1[Q!tu'!{#J!s%-=!s%R>!zc9\!s=7!s$;S1]!yo'S1^!yr%!uW1_O2S1`!vY+<G!sB$p,2mb!x-%mbp,3mszO2S1aO3S1b!sP%=_S1c!zR$!sL%!v/I=Q!#3G&d!s,%e!t{/f!s1,g!y8$UBO3S1h!w9'!s9%Q!y^%iQ1aO2S1j!sD'a!uP1k!s>$!zZ%a!xS%!xP%!t}$!yJ%l!sJ1!}91!sL+m!sL1!~F'!s6$D!sN-n!sK/!}v&!s6$G!sK-oO2S1pO2S1qO2S1rO2S1!we$!zC$uO2S1v!y|L!y@%!ys8!s;%9O1!s$Kg00>9S1w!tz%!va$x!tT$!xT%w!wU%1Q12Q!sK+!tn$fO1O2O3S1y!u'-5!}q$g!uZ$z!x-+!sm,!sC+{!sw0g00?F!z/%!xU&|O2S1}!vg&}!},d4Q!|PS~O2!s$'S20!wa'T!#8d+CO2S21!~uR!x$5!{p$S22O!tbE23!zD,S24!tI'D!{g025!tw+!#9z%FO2S26!sT&!sj$!zc&S27!zf%!sg18O2S29O2S2:O2S2;O2S2<O2S2=!u|-3ctx!ul$?O1S2>O2S2?!t1-3ctxO2S2@!xo%!sV&!sN%A!t=1BO2S2!vk$D!}#'!z<&!#:L&IO3S2E!s:%g00?cS2F!#:v%1Q1MO3O2!z%+!#?N&!u+$G!#;D&S2H!sH'KQ1!t@$I!{H&!sq/JO3!x`'J!tZ42eb!tY&K!sa-2eb!tS32G!#<&%S2L!tD'L!tD&M!sa5!tC-N!t@$!t=&gl!t=$!s{/!#<P3JO!#>B$!se%OO2S2PO2S2QO2S2RO2S2SO2S2TO2S2UO2S2VO2S2Wg00A<S2Xg00BMS2Yg00Bm!~M$HO2S2Zg00CMS2[!s9%Q1Rp,2spO4Q2YQ2ZQ!s?,3!{A1!s/24!{P1!{_+dO1S2!}E&S2]!{L3^!s73_!|m4!st$!sO5`!tqB!tz2=!tn92!#30ES2a!tc9!t%6!sD;!#;X$2bO1S2c!s}'!v:$eO1S2f!tL?g!wSN!tE2!uu4!tP%h!t==O1S2i!s1,j!t9-=Q!s@/k!tdK!wO84Q!xz3!s$3S2l!w<7!uQ;!uu/!yH%!u[@!s$/S2m!uB62!#Dx$!tP-!x#'O1S2nO2S2o!sL7!tX,!xb&p!t8/qO2S2r!t=H!uX0!#N@'S2s!s1,tO2S2u!sc5=Q!sL/vO2S2w!uYI!#B}+2xO2S2y!th8=Q2!#C[-2zO2S2{!uLN2d!se,O1S2|O2S2}!sV/!yU1!#;y0S2~O2S30!t?6Q!#Dm%3!vQ$S31O2S32Q1i!sR6!#@}+!u15!#>9+D!sB7!#<\%G!sB6!#:e$!#N<&!#9h+O2S33!sV62e!#HT%eb!#8x+O2S34!sS7glQ1NO4g00CmS35Q2ZO1O3!s$AS36f9f8O3f0Q1SQ2WQ1OQ1[Q2VQ2XQ36f=f<!sC%!#Lj$UQ1Z!sC,Af@O3pB1000f0!sC&1OQ1VQ1Y!sL,EfD!sL/!sC$1OQ1WQ1X!sL,IfH!sL/!sC'1OQ1`Q2U!sL&MfL!t]%!s:$1OQ1vQ2T!sC&QfP!sC%!#Gh$bQ1u!sC,UfT!t-/!sC$1OQ1hQ1t!sL,YfX!sL/!sC$1OQ1jQ1s!sL,]f\!sL/!sC$1OQ1kQ1r!sL,af`!sL/!sC$1OQ1lQ1q!sL,efd!sL/!sC$1OQ1mQ1p!sL,ifh!sL/!sC$1OQ1nQ1o!sL,mfl!sL/!sC'1OQ20Q2S!sL&qfp!vE$!s:%1OQ2=Q2R!sC&uft!sC%=!s@$1Q2<!sC,yfx!t--!sC%1OQ24Q2;!sL,}f|!sL/!sC$1OQ25Q2:!sL+p+01Bp+01A!sR/!sI$1OQ26Q29!sR0Fp+01E!sR/!sI$1OQ27Q28!sR0Jp+01I!sR/!sI'1OQ2DQ2Q!sR,Np+01M!ui%D!sF$?Q2C!sI0Rp+01Q!su/!sI$1OQ2@Q2B!sR0Vp+01U!sR/!sI'1OQ2JQ2P!sR,Zp+01Y!tI%!s@$1OQ2NQ2O!sI,^p+01]!sI%NQ2Og00DMS37!#G]%Q1!#W2X!s%;=!s%:!sA>!s%-!#:l-!s$1S3!#:B+3!#QJM!s$3!#JO/3:!ur$!s8'!u|~!u|&=Q38!trE!s$CS3;O2O2S3<p-0!s%/Q1HQ35g00E`S3=O1g00FLS3>Q!s3'lS3?Q1Hf!us$@g00GJS3AQ1H!sE$GhS3Bg00HLS3C!s;'I7S3Dg00IVS3EQ3Eg00J6S3Fg00JVS3GQ!sQ&Q3DQ!sG$Q!sB$K:S3H!sB7f3O6S3IQ!s`9!s=<!sr94O6S3J!s[R5O6S3KQ!u1=^S3L!sB:LBS3M!#PJ$LmS3NQ1H!#P/$3Og00MPS3Pg00N7S3Q!sA$5O2S3RO4g00NZS3SO7!td;6O6S3TO7O7!sJ=7O6S3UO7O7g00O:S3VQ3EO1Q!t}9Q!tx$Q!ts&IO2Q3PQ3RO4Q3SO7S3WO8g00O\!sb,FO2S3Xg00P>f0f2g00Q0g00QJS3Yg00QjS3ZO2Q1cQ!s6$RJf0f2O2Q3ZO3dg00S6!t9%f1O3O4S3[i204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123i244__p!s4%4i254__p2!s4$5i264__p3!s4$6i274__p4!s4$7i284__p5!s4$8!|161Of!#5N$Of2Q1Of!#Rw&1;f0O2!#i9$O2!#hj&1!uG%2S3\!#79$pB1123!s+$4!s+$5!s+$6!s+$7!s+$8f0Q2VQ1XQ1VQ1UQ1Sp,1tp,2KFO7i297__arith!um$9!t2%!#gl%3]ei2:1H!sA$:Q3]Q!#7R+!~O'!#E9&!s%42YQ3=g00SUS3^g00TAS3_!zm%TjS3`!s1%USS3aQ!s%7g00V2S3b!#3l$cO1S3dO1S3eO1S3fO1S3gO1S3h!#6<$iQ!t'$Q!s~$!sg$!#E2%j!s9'bO2S3kO3S3lO3g00VQS3mO2Q35Q3=O1O3Q!#4K+W=S3n!s\$!s+/?Q1Hf6O2S3of8g00W[S3p!zm$O4f2!sL08O2f4Q!sD+O4f1!sr67O2f3!sL,f8!s>&!}`$qO4O4S3rQ!#5k%Q3B!#4Te:O6S3s!}\B!#36$!#Tz%2S3t!}d$!}r$3;O2!}l+uO7S3vQ!~Y+!to:!t:>g00X9S3w!tE,2cO2S3x!#31&!~e$yO3!tP$t!tH+z!tC_Q!t>/1=Q16!u]%{!tC'CO2S3|!tC2!t@mdO2S3}!s4'7O2S3~O3S40!t>y2pO2S41!uS'MO2S42!uS%40!t;n}!t0'gO2S43!|s$X\S44Q41!t5K!{2P;O6S45!v#NbO2S46!tu'AO2S47O3S48!w?0!v+iRQ3OO3S49!xC:!si?!s[&!tu%!#D6j!s%YEO1!s$uS4:O2S4;!w7'8!s$1Q3XQ3[!#=>$!#=2$!#=%$!#<y&;4__x!s4%;i2<4__x!#<k$<i2=4__x!#<k$=i2>4__x!#<k$>i2?4__x6!s4$?i2@4__x7!s4$@i2A4__x8!s4$A!#={$!#=s$S4!#;-B1Of8Q11f1Q3;O2S4=O2S4>!#iF$f8!#4p$4?f2O2S4@!s=,CO2S4Af3!#iq&f6!#9'$!s6+8!}a$Q12f7f9O2S4B!#@}$1H!sD&gO2f9O3Q1Of?!sZ,AO2f7!#>l'2f7Q1;O2f8!s~/;O2Q4:O2!#?&'!s+M!#?T&;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!#?~-S4Cf0Q1^Q3:!#\D&!#\h&!#ux$p,2UB!#}9&res!#Lz+p,1tf1fHfQfqfufyp+01E!#Rs$B!#@D,<!uJ$S4De!#@>%4Dg00YCS4E!$%a%p+01Qf1f0O5g00ZcS4F!x3+!#BV&If0!vI$f0!}1$5O1O!x%$G!sG'<Q12!}LK!#P+>S4Hg00[=S4If0!u1&JO2S4K!wq%4IQ1]f0O2S4L!#Bn$!tW%Mi2B1k!z\$BS4NO2Q!u<%4N!#So+ep+01d!#\+$HQ4M!uV&3\!zg%!uO0O!uO04HQ4If1!t^&PO2S4Q!t^/1O2S4R!t^'!t@,ip+01h!t@%!vg'!{B%f3!t>1S!t>64!t>&TO2S4U!t>/4O2S4V!t>+!sa55!sa&WO2S4X!sa/5O2S4Y!$%b%!tw+mp+01l!tw%!sp17!sp$O2S4Z!sm/8O2S4[!sm&!#F~-Q4<Q!{;dVf_p+01@p+01Dp+01Hp+01Sp+01W!{D+!{92[Z!{6-[f0O4Q!{//!zi&W!vK02>Q4J!~u'4IQ23f0O2!yn,O2S4\!yk']!yk,]!vX+23p+022!yk+\!t:$O!t::P!t:11!t:/!sy,7p+026!sy$!y-&!sp5T!sp14!sp0!sY9W!sY15!sY,!tI,;p+02:!uD%!sh5If8!yn&^!sr18!sr-!s[59!s[&_!s[19!s['!tM,?p+02>!zE1!sj%;!zE&!sg/<!sg+!#N?4!s%5Q1H!#LD&!#LB&Q3@!#JfZ!#Xm<!#X;<!#Wx:Q3T!s@<U!#Y}h8O6S4`!s[<!#WDD23!#WD24a!t;;9O6S4b!#Da$s!#X~$!#Y+&!#Cn&W!#@^B!#?T-!s+$!#@0$!#@$$8i2C4__p!s:%Ci2D4__p!sB%Di2E4__p!#@D$E!x|?!#Vd%!#Va+f4Q1Of!$/z$Of!$/l+!#9f$c!#?$$f8O!$2K'O2Q!#VrN!s+$C!s+$D!s+$Ef0Q2RQ2;Q21Q2!#o;$`Q1[Q1S!#60+2KFO:!#W-0!$27'4d!#5Z'd!#W,SQ3^!#Uv&!#V#1gO2S4eQ3kO3O3Q!#Ug8Q!#T3E!#RdDz!#Jti|O3S4f!#P9r41Q3{O3S4g!#Sp04h!u,g~Q!#Q$'g!t$+i!u,i43O3Q44Q3~!t$+j!#PvY!#P[I}Q47!#Us1O7S4k!uFg6Q3O!#X<24l!#PEI!y+$!#MmY!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$!#M5/!}3B4>Q!#Lb'2Q1CO2!#L_&4B!#Ca$m!sD&9!#L\'8f!#Bd%n!#L\+9!#L\$:O3S4o!#L_-9!#L_,S4p!s<,!#Lb%S4q!t<$A!#L^~!#L^7!#DF4!#D>6!#CO$!#DB+!#5E$f1fifr!#D7+p+01[p+01fp+01j!#Ld/D!#?Y%r!#5u'rQ4E!$Bn,fy!#L`$!#DR6!sf%!#K7&L!$Td-O2S4s!xS$BS4t!#D?+t!#@R+Fp+02E!#D?'s!#D?,!t#%!#JX&R!$Ue/!sf+Jp+02I!#D+-!s]%!#Iw&V!$VD0!sF+!#I\&Y!$KD,!s{+Np+02M!#B7'DQ!#ID'[!sU-!#A}F!#<0/!#B-~!#B-~!#B-L!#Ak<4b!sq<s!#6I>!s@:!#B+;<O6S4u!#A{-!sN9=O6!#BJw!s+$C!s+$D!s+$Ei2F4__p9!s4$Fi2G5__p10!s5$Gi2H!s5$!#rs$H!y]H!#BgEf7!#\A%Of9!|`$c!#5g$!s$%f;!#Brm!s+$F!s+$G!s+$H!#C+%8Q26Q25Q24!#C57!#5#%2KFO=!#C51!$MZ&4v!#4>'v!#C5mhO2!#C2~!#C2&!#BhHyO3S4w!#k{sxQ!#n:S!#C+D!#BLD!#AlD!#@pD!#@8Kw!#@8~!#@8Y!#>z$1Q1FO2!$gY$!#?3&!#@F&4mQ4nQ4oQ4pQ!#??%?!#??~!#??B!#\W=!#??3!}O$f1fxp!$9a&b!#?8+p+025p+029!#?B/G!#?B%x!~&+x!#?B$!$Y9&f|!#?B?G!#?B0!$l3'O2S4y!w]$BS4z!#?B+z!#=]+Up+02T!#?B'y!#?B0G!#?B0!t#+!sf,Yp+02X!#?B1G!#?B0!s],!sF,!#?B-!$c;&!s{+]p+02\!#?B'G!#?B0!sU'!#?BIQ!#?<~!#?<~!#?<8!#Yj=!#?<R4a!#YD%Q45!#>#-!#>%~E!s+$F!wvB!#=U=!#Y;%!#=U$Q4c!#Y3$f9!#=E-!#=Gif0Q2QQ2BQ2?Q2=!#=533ctx!#=3$;!#=30!$b\%4{!~,+{!zk3Q!#<t8!#<k$cO2S4|Q3lO3S4}!#<o1S4~!{,,!$-b,2O2S50f1!$-e+!{I[JQ3u!#}2k!#`y$>O2O3S51!#}:U!s[%!#:a/!#:UK4!#:$,Of2Q4=!#9d'1!tc$!#9u,2!s7$!#9\6!#9804f0Q3:!#8A-3ctxf1f{O5!xu,2!#Rg$S52!xr'52Q4E!$hW'p+01@!#7z>2A!#7z/!yi%O!xS$!uX%BS54!#7x'54!#6;+dp+02c!#7x&53!#7x/2A!#7x/!s}'!sd,hp+02g!#7v02A!#7v/!s[+!sD,!#7t,!sD%!sw,lp+02k!#7r&2A!#7r/!sS%g00]:!vm$!$wz%ap+02I!#p}8!$lO$2mbO2S5!#IF$!vA%!s9$!#9X&a!v\&k!~o'S56!vU'7!vU,7!tv+31p+030!vU+6!vU,!t4,R!t45Q!t4-!ss,5p+034!vd-!sj,V!sj5U!sj/!sS0Y!sS5X!sS+!t=,9p+03!$YD$!sb,[!sb4!#w$%!#px%k!x2-!#w$$9O2!sZ;_!sZ+!tD,=p+03!$ZE%!si';!si=If<!#q$,k!sH8=!sH/!t8,Ap+03@!#>N'!sW-?!sW/g00^ZS58!%//++03Dp+03CO2S59Q1RO2!%'Z$sp!sB$!uy+!sW$59Q2_!sH$Q2`!sF+S5:!sI1a!sI&g!sI-;!sI1j!sI&k!sI-<!sI1!$pZ%2m!sI-=!sI1!%,X$Q2r!sI->!sI1u!sI&w!sI-?!sI1y!sI&{!sI-@!sI1!${/%30!sI-A!sI03!#6#&i!sI-B!sI0!$cC'!sP&!t>/C!sP/!%$Z3!sN,D!sN2!%$]0!sN,E!sN1!%3&+33!sL-F!sL1!%2o'34!sK-G!sK2!$u;'N!sK-Hg00_5S5IO2S5JO2S5KO2S5LO2S5MO2S5NO2S5OO2S5PO2S5QO2S5RO2S5SO2S5TO2S5UO2S5VO2S5W!#F;7Q!#MC4!#>]8eO2S5X!s:1dO2S5YQ4}!#Ta5S5Z!#>p2!#>v,4O2S5[f2Q3o!$F|-q!$Fo-O4S5\!#?5Y4`!$>7L16O2S5]Q47O3S5^Q3PQ46!#kd&5_!$?~\!#S&?6Q3PQ3}!#?|'!t|@}Q3Pg00_QS5`!u/-!$pj%2S5a!$?6$5b!#np'!#B$itO3S5cQ3PQ5^!v2+d!t''g00`4S5e!t0U!sz&!t~'Q4b!#V#&!#Uuc!#UiCOf6!|z$2f3!$Cn$5f!zO%g!#7>%1f5f6!}G$f6Q1Qf3Q1!#`#%!s^&2f3O2S5hQ12f5!sj&iO!%=u,3!sw%jQ1Qf5!sd&f!#VI:!#V'H!#Uw,!#9B+FO2Q1^p,2lo!#DK/res!sJ+E!sO$p+0!#92$;p+03C!#J\&!#DV&8Q5:Q5W!#3$<!#Iw4!}^%f1Q50O4S5k!#IpZ!zG@!$Fd$]O2S5l!yH$a!|@+JO7S5m!{N`5aQ!$+:/5n!su+!{;;K!u#G2`!$,<1!#JaS!{%6!#@F$]f1!#J`$S5oQ11!%FR$S5pQ10f5Q11Q2`f!zi$!#Jn@!yc-!#@A%F!yB$O2S5q!#?w%_!y_&!yU0DO6!yP4;Q5V!yPH!y;E!x?E!wjlg!wju5oQ!wP/g!wPS5q!#Co%!wAL<Q5U!wA~!wAzk!wA~!wA%k!wAWj!wAP=Q5T!wA~!wAzm!wA~!wA%m!wAWl!wAP>Q5SQ1!#F2<!#F#'4|Q3j!#Et+!sM3Y!sM-kO3S5r!sP&S5s!#FI-tO3S5u!#FN7!#FD$!$e{'1!#F_%3O2S5vO4S5w!xkDd!#:b`]!#:b1x!ybD!#C6U!#D@$!#E>%Q3PQ5]!#F9G!#Gv$!#=L'S5yO7S5z!{3D!#DjD!t`,!{?%nO2O3!#GuH!s`2qO!$9u%!{{2!#EbTQ!zR/!#D8$0!#=6${Q5fO2S5|Q11f4!s:%}!#D^+4!$4B$5!#E8$5i!#Dm$~O2S60!#P6&j!#ED$!u_$!#E_&5!u4$f3!}#6!#E2=f0!#sM+!|q$!#DU'Bp+03Cp+03HO7S6!ue%9!}&$?Q5R!uV0!{w-!{Kg!zvF!yMwt!yM\v!yMy5|Q5}Q!xe5t!xe1v!xeUQ!x>0@Q5Q!x>~!x>~!x>@x!x>\z!x>~!x>6x!x>1z!x>cAQ5P!x>~!x>~!x>@|!x>\~!x>~!x>6|!x>1~!x>cBQ5O!$b00!tT/!s%%!#@^14e!#A625Y!#A6%!#A89!sX+!#``%fO2Q5r!#`]5!$6B,!#_{D!#?G\46Q3}O3S62!#?J0!#_mG!y3H42O3S6!y-$6!%$:&!t$f46!$Py'!#WI,!|>B!}&O!#_K]`Q!{~/31!|`L6!|M1S64!$74-!#`7^Q!{25!#AB+f5O2S65f3O2S66Q!#_}$!#`>&MO2S67!|s$f6O2S68O!$uO,6!$Oq$4O3!}R,6Q1A!}R&f7!$vA$!t9$68Q1Qf7!v/%!t0'7!t0$!%5h$!}p8!}|D!s+$!#`G%f0!$6~'!$6y+2UBp!#_}/Lp+02Xp+02\!#B]'D!#`/5CQ5N!$3F>!vs6!#kK95vf6!#k:+6!%3Q7!#LG$!sJ%o!sJ1O4!#k]]!$2NR!$Jd<!~OI5]O3S69!#9R+3x!%'x&hO!~k$:!{sI:!si$!#bo$~!%4V'!$4'4!v0P!}vAlQ!#nK-Q45!#4Za!#n4%!~/,;!#3fB4u!v4B9!sx2<!#l6sB!$7E3!{]D!$MC3!~<&1f2O2S6=Q6!#N$%65Q!%tc-!#e;+4!#kv$!#lz$!s@$0f=Q66!#l1f!s+$!%A{2!#XV$!#zm/_Q1zQ1yQ1xQ1|!%xF+!#3N'g!sV-!#3S'C!#Y/,>!#3I3DQ5M!vH0!#DS~!#DS8!#V{_|O3S6>!#>Z1y!{|-!#;m]!#WJ'6?!{ZB>!#E+z!#Uf-C!#Uf%5~!#:P'5j!#;a$!$dc&5!$KC'!#UTX!$JA%!#UX9GO7!#Ee,EQ5L!yP;!#9#%0!#92-!#}_/!#8}C!weE48!#B4I!#5&,!zAxyO3S6A!#7?0!#6s@8!yu0!zkE!z>DA!z>~!z>+F!z>2!z4/F!z4`!$[g$!z4:F!z40FQ5K!#878!#L7$5sQ5t!#Kb-w!#KbZ!$LZ<!zZ@]Q44Q4!#>K+!$M1X!t1E!#?^%JO2S6B!#?a/!{TZ!y{C!{W+6B!#SL3!{#F!#>F&!#>DW!#>8/S6C!#>%90!$My%cQ1H!#J9$!&+~$!$N0'!s?'!&+\'!#Ip&=!#Jz$D!#Ju+JO2f1!sI-5h!%Ac&65!#o6E!#>0-!#=|/S6Ef0Q2IQ2HQ2E!%tu,!s-%!{l01Zp+03@O9!{g-GQ5JQ6CQ!sm%MQ2LQ2K!%u6+!s,$!sk1Vp+03?!sk0HQ5I!vV,!$VU3!#7d+5v!#7RD!xb>4O7S6F!y4+6F!xnO!xG11Q5{!$LV/1MO2f0!wh'!x%%67!wz%!w[;f0p,2gl!#3q0>O4!v9%g00h:!#L=$!s$=!$CU+!$Bq%3ei2I4KDC!$lG$Ii2J4KC!s4&Jf1f0O2n210100001012!s/$0!$m+$:i2K4KE!sT&K!sT+1!sT;L4KB!sT&L!sT'0!sT<M4KA!sT&M!sTEN3k!sS&N!sS%i2O1x!sX112O000i2P1!$Ox$Pi2Q5KCFc!s_%Qi2R5KB!s5'R!uGES5KA!sU'S!trET4k!sT'T!sT7!tn%!ti'U2G!s2%Ui2V1G!s1$Vi2W5KCFs!sl%Wi2X5KB!s5'X!u$EY5KA!sU'Y!u$EZ4k!sT'Z!u$C!tz%!tu'[5KCFn!sa%[i2\5KB!s5'\!tuE]5KA!sU']!tuE^4k!sT'^!tuQ_5KDFt!}w%_i2`5KC!s5'`!{eEa5KB!sU'a!tuEb5KA!sU'b!sUEc4k!sT'c!uLIi2d!u7$!v%%di2e!to$!s5%e!w=Ef!to$!sU%f!toEg4k!sT'g!w=Qh4F_gl!s`$hi2i4F_eb!s4$i!tsEj5F_lst!s5$j!sUEk3Fc!#7A$ki2l3Fc!vp%l!u#+!xL<m3!}d'm!v&C!tUEn3Fs!tU%ni2o3Fs!tU%o!tUEp3!}9'p!wYEq3Fn!t5%q!sSEr3Fn!tU%r!sSEs3!|q's!v+et4F_sh!s4$t!sTEu2C!$i<$ui2v2C!#Y/$v!u%Ew2C!#Ya$w!t2Ex2C!#C%$x!s~Ey2C!#C[$y!sREz2C!wV%z!sRE{2C!wU%{!sRE|2!#;5%|!wTe}5F_re!%4p$}!sUE~3Ft!uv%~i303Ft!uW$30!{1D313!#5#%31!uXD323!#3c%32!uYd334F_lo!st$3!st=!#AV$f8f7O3ei343KF'pB2134i352E!u^%5i362E!u=%6i372E!tt%7i382HK!s2$8i392HB!s2$9i3:2HA!s2$:!t^$Bi3;1!s7%;i3<2D!t#%<i3=2D!t#%=i3>2D!t#%>o").
Qed.

(* [comment removed for export] *)
Lemma KS_obj : forall A k, ((AddrAU.img_hi <= A /\ A + k <= 2147446784) \/ 17594333495296 <= A) -> A + k <= ATOP -> 0 <= k ->      (* [comment removed for export] *)
  (A + k <= t \/ t + 4096 <= A) -> (A + k <= res \/ res + 137439023104 <= A) ->
  (A + k <= nodes \/ nodes + 1048576 <= A) -> (A + k <= store \/ store + 8388608 <= A) ->
  (A + k <= mb \/ mb + msz <= A) ->
  disjoint_from (WfS sp t UB gq nodes store lst eb gl) A k.
Proof.
  ltac2:(KReplay.run1z (kr_t_ASF_store ()) [] "#&nWp%1p%2p%3p%4p%5p%6p'2p'3g0000S10Q10g0030S11g003JS12g000NS1!sI$jS14g001HS15Q!s%Cg004BS16Q16!s7$6Q!s2,!s%%6g001mS17O1O1S18!s,%9!s,%:O1!s$CS1;f1O2Q!tk$3eS1<f1f0O2Q14Q!toF!ta16!s%L!t}&=!te=>!s1,?!sL;O1S1@O2!u5$!u#L!u05!s%J!s}J!uQ&AO1S1BO1S1C!u%3DO1S1EO1S1F!uJ9G!s=7!s$;S1Hf1O2S1I!u~&<f2f1O2g007oS1Jp,2rcO!xR+2RS1Kf!vR$1!sU&4f3O2p,1t!sg'p,1t!vn$!ts$LO2S1Mf4O!s[05f4O2p,3res!s],3res!yPO!s28!s%/!v?&S1N!ue,OO1!s$ES1PO2S1Qf5!u,16f5O2p,5nod!u//!s6%!u1$OO1S1RO2S1Sf6!sc17f6!sc$store!sc-!s6$!un1!ts&S1TO1S1UO2S1Vf7!su18f7O2p,2mb!sr,2mbp,3mszO2S1Wf8O2!sI$KFg006BQ12!s%$3Q!xF+p,2lo!sf$!s0$g009:S1Xp,2spQ!x&%YO2O2S1Z!sd%g009WS1[!xS%!sG$\!s=%:o!s:-]!t7'L!y0%S1^!s5$M!tI,O2S1_O2S1`O2S1aO2S1b!tp-H!y4'S1c!s7$Q!sa/O2S1d!t`+<G!s?$!uv$Q1WO3S1e!s@%=_S1fQ10!v<'!yu@9!xo/g!s1,h!vc$UBO3S1i!tn'<!s9$!sv$!}^$jO2S1kQ1WO2S1l!sL'W!uf1m!s>$!x0%W!|B-M!x6&O2S1n!sJ1!|1-Q!sL-o!sL1!zP0S!sN-p!sK/!z8/V!sK-qO2S1rO2S1!w6$!wv$uO2S1vO2S1wO2S1x!wa-!}XA!#5E'!#5Z76Q1DO1!s$KS1yg00>9S1z!t}%1O!tT%!xB%z!w]%1Q1<Q!sH+!tn$gO1S1{O2O3!u'-7!{V$g!ud$|!x6+!sm,!sC+}!sw0g00?F!|e%Q!xU%~O2S20!vg%20!#92c5Q!#7ZQ2!{h$!s$%S22!wa'[!#48+RO2S2!ur+;!y7,S24!s<'S!zZ025!sj+!#4?%UO2S26!sj/!yV&S27!yY%!sg18O2S29O2S2:O2S2;O2S2<O2S2=!to-3ctx!vO$NO1S2>O2S2?!t1-3ctxO2S2@!wb%!sV&!sN%A!t=1BO2S2CO2S2D!{r'!y/&p,3lstQ1KO3!s7%g00?cS2E!s?%O1Q1jO3O!{6+!#9q'LO2S2F!sL&!sE0!sv$4Q1FO1S2GO2Q1QO!zE'!s~-2GO3!w]'H!td42eb!tc-!s^$2eb!t]32F!s=%!tN/2ebQ!tE7!se%!tD/I!tA$!t>&gl!t>&!t#,gl!#8|,gl!s|,!se%JO2S2KO2S2!v&$MO2S2NO2S2OO2S2PO2S2QO2S2Rg00A<S2Sg00BMS2Tg00Bm!}K$0O2S2Ug00CMS2V!s9%Q1Yp,2spO4Q2TQ2UQ!s?,4!{~1!s/2!|>5!s5%8O1S2W!{u'X!|-3Y!s73Z!}[4!st$!sO5[!tqB!tz26!tn9!ti'!s$?S2\!tc9!t%6!sD;!#D\$2]O1S2^!s}'_O1S2`O1S2a!tL?b!wSN!tE2!uu4!tP%c!t==O1S2d!s1,!#@}-6Q!s@/f!tdK!wO85Q!xz3!s$3S2g!w<7!uQ;!uu/!yH%!u[@!s$/S2h!uB6!#GD+!tM'!x#'O1S2iO2S2j!sL715Q1=O1S2k!sT,lO2S2m!t3H!uN0!#Jq'S2n!s1,oO2S2p!sc56Q!sL/qO2S2r!uOI!z=+S2sO2S2t!th86Q2`O!vT-uO2S2v!uLN2_!se,O1S2wO2S2x!sV/!yK2!#R7/S2yO2S2z!t?6X!#Ci+CO1S2{O2S2|Q1k!sR6!#?q+}!sD4!#=,+S!sB7!#<]%V!sB6!#9n$!#9w&!#9_+O2S2!t672eb!#8~+!#8n&O2S2~!sS7gl!#8U'1jO2S30O4g00CmS31Q2UO1O3!s$AS32f;f:O3f0Q1ZQ2RQ12Q1bQ2QQ2SQ32f?f>!sC%!#IP$\Q1a!sC,CfBO3pB1000f0!sC&12Q1]Q1`!sL,GfF!sL/!sC$12Q1^Q1_!sL,KfJ!sL/!sC'12Q1dQ2P!sL&OfN!t]%!s:$12Q1xQ2O!sC&SfR!sC%!#Fi$eQ1w!sC,WfV!t-/!sC$12Q1iQ1v!sL,[fZ!sL/!sC$12Q1lQ1u!sL,_f^!sL/!sC$12Q1mQ1t!sL,cfb!sL/!sC$12Q1nQ1s!sL,gff!sL/!sC$12Q1oQ1r!sL,kfj!sL/!sC$12Q1pQ1q!sL,ofn!sL/!sC'12Q22Q2N!sL&sfr!vE$!s:%12Q2=Q2M!sC&wfv!sC%=!s@$3Q2<!sC,{fz!t--!sC%12Q24Q2;!sL+p+01@f~!sO/!sF$12Q25Q2:!sO0Dp+01C!sR/!sI$12Q26Q29!sR0Hp+01G!sR/!sI$12Q27Q28!sR0Lp+01K!sR/!sI'12Q2DQ2L!sR,Pp+01O!ul%D!sF$?Q2C!sI0Tp+01S!su/!sI$12Q2@Q2B!sR0Xp+01W!sR/!sI'12Q2HQ2K!sR,\p+01[!tI%!s@$12Q2IQ2J!sI,`p+01_!sI%IQ2Jg00DMS33!#Gn%Q1!#O8F!s%M!#;r0!#_a>!s$C!#Ib/34!tt$!s8'!t~|!s%/>!trE!s$CS35O2O2S36p-0!s%/Q10Q31g00E`S37O1g00FLS38Q!s3'lS39Q10f!us$:g00GJS3;Q10!sE$GhS3<g00HLS3=!s;'I7S3>g00IVS3?Q3?g00J6S3@g00JVS3AQ!sQ&Q3>Q!sG$Q!sB$K:S3B!sB7f3O6S3CQ!s`9!s=<!sr94O6S3D!s[R5O6S3EQ!u1=^S3F!sB:LBS3G!#O`$LmS3HQ10!#OE$3Ig00MPS3Jg00N7S3K!sA$7O2S3LO4g00NZS3MO7!td;6O6S3NO7O7!sJ=7O6S3OO7O7g00O:S3PQ3?O1Q!t}9Q!tx$Q!ts&KO2S3QQ3JQ3LO4Q3MO7S3RO8g00O\!se,@O2S3Sg00P>f0f2g00Q0g00QJS3Tg00QjS3U!#P9$!s6$RJf0f2O2Q3UO3dg00S6!t<%f1O3O4S3Vi204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123i244__p!s4%4i254__p2!s4$5i264__p3!s4$6i274__p4!s4$7i284__p5!s4$8!|4612f!#4S$2f!s'$!#Wy'Lf0O2!#g|$O2!#e}&3!uG%2S3W!#6>$pB1123!s+$4!s+$5!s+$6!s+$7!s+$8f0Q2QQ1_Q1]Q1\Q1Zp,1tp,2KFO7i297__arith!um$9!t2%!#cZ%3Xei2:1H!sA$:Q3XQ!#6W+!~R'!#DN&!s%42TQ37g00SUS3Yg00TAS3Z!zp%TjS3[!s1%USS3\Q!s%7g00V2S3]!#3o$^O1S3_O1S3`O1S3aO1S3bO1S3!#6?%dQ!t'$Q!s~$!sg$]!s?%e!s9']O2S3fO3S3gO3g00VQS3hO2Q31Q37O1O3Q!#4N+W=S3i!s\$!s+/9Q10f6O2S3jf8g00W[S3k!zm$O4f2!sL08O2f4Q!sD+O4f1!sr67O2f3!sL,f8!s>&5O2S3lO4O4S3mQ!#5n%Q3<!#4We:O6S3n!}_B!#39$!#T,%2S3o!}d$!}u$35O2!}l+pO7S3qQ!~\+!to:!t:>g00X9S3r!tE,2^O2S3s!#34&UO2S3tO3!tP$o!tH+u!tC_Q!t>/16Q1A!u]%v!tC'RO2S3w!tC2!t@m8O2S3x!s4'BO2S3yO3S3z!t>z=O2S3{!uS'jO2S3|!uS&z!t;nx!t0'hO2S3}!|s$X\S3~Q3{!t5K!{2P;O6S40!v#M2]O2S41!tu'PO2S42O3S4!xW1!v+iLQ3IO3S44!xC:!si?!s[&!tu%!#D9j!s%YTO1!s$uS45O2S46!w7'8!s$1Q3SQ3V!#=>$!#=2$!#=%$!#<y&;4__x!s4%;i2<4__x!#<k$<i2=4__x!#<k$=i2>4__x!#<k$>i2?4__x6!s4$?i2@4__x7!s4$@i2A4__x8!s4$A!#={$!#=s$S47!#;-A12f8Q13f1Q3!uL$8O2S4!#<6$<f8!#4p$4:f2O2S4;!s=,RO2S4<f3!#h|&f6!#9'$!s6+8!}a$!#|F$9O2S4=!#j8'!sD%hO2f9O3Q12f?!sZ,PO2!#|7&!#}'$Q1LO2f8!s~/LO2Q45O2!#?&'!s+M!#?T&;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!#?~-S4>f0Q1cQ34!#[Y&!#[}&!#t%$p,2UB!#}x&res!#}Z-1tf1fHfQfqfufyp+01Ep+01IOB!#@D,M!uJ$S4?e!#@>%4?g00YCS4@!#}O%p+01Qf1f0O5g00ZcS4A!x3+!#BV&K!$1U$3f!}1%7!#|{%4B!sG'MQ1<Q1@g00[=S4Cf0!tE&DO2S4E!w,%4CQ1Hf0O2S4F!#B&$!sk%Gi2B1k!yp$BS4HO2Q!tP%4H!#R0+gp+01f!#ZH$0Q4G!tj&3W!y{%!tc0I!tc2Q4Cf1!t^&JO2S4K!t^/1O2S4!$$>%O2!t@,kp+01j!t@%!u{'!zV%f3!t>1M!t>64!t>&NO2S4O!t>/4O2S4P!t>+!sa55!sa&QO2S4R!sa/!s=$S!$##%!tw+op+01n!tw%!sp17!sp$O2S4T!sm/!}B$U!sm&!#F:-Q47Q!zOdVf_p+01@p!#ZH&Hp+01Sp+01W!zX+!zM2[Z!zJ-[f0O4Q!zC/!y}&^!vK02>Q4D!~1'4CQ1;f0!$3X&!yp'V!yk'W!yk,W!vX+25p+024!yk+V!t:$I!t::J!t:11!t:/!sy,9p+028!sy$!y-&!sp5N!sp14!sp0!sY9Q!sY15!sY,!tI,=p+02<!uD%!sh5Cf8!yn&X!sr18!sr-!s[59!s[&Y!s[19!$7b'!tM+Ap+02@!zE1!sj%;!zE&!sg/<!sg+!#MS4!s%5Q10!#KX&!#KV&Q3:!#IzZ!#X+<!#WR<!#W7:Q3N!s@<O!#Y<h8O6S4Z!s[<!#V[E;O2!#VX04[!t;;9O6S4\!#Cu$n!#X=$!#XC&!#C&&R!#?rB!#>h-!s+$!#?D$!#?<$8i2C4__p!s:%Ci2D4__p!sB%Di2E4__p!#?X$E!x|?!#Ux%!#Uu+f4Q12f!$-L$2f!$->+!#9f$]!#><$!$:y$!s$'Q!#V-N!s+$C!s+$D!s+$Ef0Q2MQ2;Q23Q22Q1xQ1dQ1bQ1Z!#60+2KFO:!#VB0!$0a'4^!#5Z'^!#VASQ3Y!#U2&!#U;1bO2S4_Q3fO3O3Q!#T{8Q!#SGE!#QxDu!#J0iwO3S4`!#OMs{Q3vO3S4a!#S+04b!t'gyQ!#P<&4a!t$+c!u,j}O3Q3~Q3y!t$+d!#P2Y!#OoIxQ!#OY$e!#OY1S4f!uIf41!#O\%g!wP2h!#O_I!y2$!#M/Y!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$!#LO/!}9B49Q!#K|'2!#K|%i!#K|&4=!#Cj$j!sG&9!#Ky'8f:O2O2S4k!#Ky+9!#Ky$:O3S4l!#K|-9!#K|,S4m!s<,!#L#%S4n!t<$<!#K{~!#K{7!#DO4!#DG6!#CX$!#DK+!#5N$f1fifr!#D@+p+01[p+01f!#H=$!#L%-S!#?b%o!#5~'oQ4@!$@<,fy!#K}$!#D[6!sf%!#K@&F!#6v+!vn%p!xV$BS4q!#DH+q!#@[+Hp+02G!#DH'p!#DH,!t#%!#Ja&L!t#/!sf,Lp+02K!#D5-!s]%!#J$&P!s]0!sF,!#Ie&S!$Hj,!s{+Pp+02O!#B@'SQ!#IM'U!sU-!#B-F!#<9/!#B7~!#B7~!#B7L!#At<4\!sq<n!#6R>!s@:!#B5;<O6!#B%-!sK9=!sK/!#BPm!s+$C!s+$D!s+$Ei2F4__p9!s4$Fi2G5__p10!s5$Gi2H!s5$!#r5$H!yZH!#BmEf7!#[[%2f9!|]$]!#5d$!s$%f;!#Bxm!s+$F!s+$G!s+$H!#C2%8Q26Q25Q24!#C;7!#4|%2KFO=!#C;1!$L2&4r!#4;'r!#C;mcO2!#C8~!#C8&!#BnHtO3S4s!#BnssQ!#mTS!#C2D!#BRD!#ArD!#@sD!#@8Ks!#@8~!#@8Y!#>w$1Q1UO2!$eZ$!#?0&RO2f3O2Q4jQ4kQ4lQ4mQ!#?<%:!#?<~!#?<B!#\]=!#?<3!}O$f1fxp+01Bp+01b!#?5+!#[''9!#??/V!#??%t!~&+t!#??$!$Wi&f|!#???V!#??0!~z&!#??$u!w]$BS4v!#??+v!#=Z+Wp+02V!#??'u!#??0V!#??0!t#+!sf,[p+02Z!#??1V!#??0!s],!sF,!#??-!$`^&!s{+_p+02^!#??'V!#??0!sU'!#??IQ!#?9~!#?9~!#?98!#Yp=!#?9R4[!#YJ%Q40!#>#-!#>%~E!s+$F!wvB!#=U=!#YA%!#=U$Q4]!#Y9$f9!#=E-!#=Gif0Q2LQ2BQ2?Q2=!#=533ctx!#=3$;!#=30!$a4%4w!~,+w!zk3Q!#<t8!#<k$^O2S4xQ3gO3S4y!#<o;!$,y,!~H$zf1!$,|+!{F[DQ3p!#|IkH!uZ$>O2O3S4{!#|QV{!#:^3!#:RK4!#9},2f2Q4!#v[+1!tc$!#9r,2!s7$!#9Y6!#9504f0Q34!#8>-3ctxf1f{O5!xr,2A!#7v%|!xo+|Q4@!$g+'p+01@!#7w>2A!#7w/!yf%!#7u$}!#7u&~!#7u+~!#68+fp+02e!#7u'}!#7u/2A!#7u/!s}'!sd,jp+02i!#7s02A!#7s/!s[+!sD,!#7q,!sD%!sw,np+02m!#7o&2A!#7o/!sS%g00]:!vm$!$uN&p+02I!#q$8!$j|$2mbO2S5!#u^&4F!s9&!sI'W!v\&m!~l'S5!#JZ$BS52!vU+5!tv,33p+032!vU'51!vU,!t4,L!t45K!t4-!ss,7p+036!vd-!sj,P!sj5O!sj/!sS0S!sS5R!sS+!t=,;p+03!$Wc$!sb,U!sb4!#w'%!#p{%m!x2-!#w'$9!$|t,!sZ2Y!sZ+!tD,?p+03!$Xd%!si';!si=Cf<!#q',m!sH8=!sH/!t8,Cp+03B!#>K'!sW-?!sW/g00^ZS53!%#@'p+03Fp+03EO2S54Q1YO2!$~_$sp!sB$!uy+!sW$54Q2Z!sH$Q2[!sF+S55!sI1\!sI&b!sI-6!sI1!$z9%!}B$!sI'7!sI1g!sI&h!sI-8!sI1j!sI&m!sI-9!sI1p!sI&r!sI-:!sI1!$}0%2v!sI-;!sI1x!sI&z!sI-<!sI1|!sI%1k!sI-=!sI0!$ao'!sP&}!sP->!sP/!$}z3!sN,?!sN2!$}}0!sN,@!sN1!$u<&3Q2!tD/A!sL1!$t9%3Q2~!sK-B!sK2!$s]&30!sK-Cg00_5S5DO2S5!yc$FO2S5GO2S5HO2S5IO2S5JO2S5KO2S5LO2S5MO2S5NO2S5OO2S5PO2S5QO2S5R!#F84Q!#M:1!#>T8_O2S5SQ4y!#TB=!$ER34O2S5Tf2!$EU,!sM+l!$El-!#>p\!#>I?!$@%$AO2S5UQ3JQ41!#>>'!#>6?1Q3Jg00_QS5V!so-!%;;%2S5W!#l1$5X!#m2'!#@BioO3S5YQ3JQ5U!#@:1g00`4S5Z!t,U!sw&!t{'Q3O!#@[Q!#T/44!#Sl62Q13f3!$9U%f4Q1Xf2Q1LO!#5{%!#A3$f!{<$[!y2%\!#6-'f2f3O2S5]Q1Xf4!s\&f7!#AHA!#SW44f0!#6e-HO2p,2lo!%6k/!sA%G!sF$p!#:b&EO8!#Az$!#Ak%53Q55Q5R!#]m9!#O:T!x$;!#M4<C!zgC!$$_%H!$$_25^O7S5_!zR+!tI;D!t,G2[!t,2O7!#NTO!#Mm+!#@g$]!%F'%!$:\%O2S5`Q11f3Q13Q2[f1O2!xd-!#MU1!#<u%<!x&+GO2S5a!#<''5aQ1@O2S5b!sH+FO4!xG46Q5Q!xGm!w/kb!w/j!vn/b!vnG5a!#?A$!vTB7Q5P!vT~!vTZf!vTvf!vTKe!vTE8Q5O!vT~!vTZh!vTvh!vTKg!vTE9Q5N!$B+0!#9^'!vT4iQ10Q!#W#$9Q10!#9?$cO4S5d!#7;Z!#<=EW!#6l'e!#=tF!#>r%!w;2S5f!x?D!tZE!t0,!xK%iO2O3!#@yG!s`3lO2!tr4!#>gN!wl,!#=o'0f1!#X<$S5g!#>&&!$'=$!#8L%h!#G&&[Q1<f3!u5%!#>n&3!tb$!yo:!#>C%f0p,1t!#=j0CO4S5i!ym4:Q5M!ymJ!ySF!x&wo!x&\q!x&l!wY5o!wY1q!wYCQ!wB6;Q5L!wB~!wBfs!wB\u!wB~s!wB1u!wBW<Q5K!wB~!wBfw!wB\y!wB~w!wB1y!wBW=Q5J!wB:!s%%!#Sx8`O2S5j!s:&4xQ3fO3S5kO3S5lQ3hO2S5m!sa35S!sV-eO3S5n!#T^3!#T`:!#T:$f2Q3l!#TV,5T!#TV-S5oO!#TYD!x'I|O3S5p!xy,41Q3xO3S5q!xt+!#SYc41!$D,'!#=F'!s}C!{9]!#V]'S5r!sVBq!zn2!|_f!#WQ$!{},{!|_L!wL&!#PM+s!$'3&!#UxXQ!{F2!#>3'!$C?%3!#US$tO!$h:,4!$C?$3O!#dq&5]f5!}1+5f6O2S5uf!#VI%!sH%tQ1Xf5!u`%!sP+!t4$!#D1$v!$'99!}j2!s+$!#VB%f0!$&G'mb!$&L$!#?=-2Xp+02\p+03?!#V-5>Q5I!~H0g00c9!%]L,!ts$K!%gD&!s4%!s?-Q1~!u%1g00cj!sf-g00dK!vS'jQ1KO3S5wO!%Vk'!sO%<Q4C!sE$~!sX%d!%^v-5xO2!%:x&g00eD!t,1ekS5y!td,!tg'5xO2Q5yQ5x!s?$!tt'g00fG!uV/5y!tf&!#md$!s4$5!#fb%5x!s?$!sb/n!sb0w!uP'~Q!%>7+g00gT!sM85x!vg&!sP,h:S5zg00hV!ui0{eQ5{!#W/,!#6}?4_Q!%+r&ig!s-%jP!s-%k1!#a8%!#7J&aO2S5|O3Q5n!$9d+!#7:2j!#7C+5k!$:35!#779!#dg$!#7B/6Q3j!%'o6!sE,lO4!#e-~!#e-%!#\e$y!#PQ%!${>$WO2S5}!#3v'!s}V5WQ3~!#8o&}!t4'!#4u0!$,lS!#:&G5UO3S5~!#?},}!uM'kO2O3S60!#6GG60!si$!#6~$1!%-C'!$-V4!#aXg\!#BEG!vd%@!t[-Q5^!#9gD!#R3B!vL&!#R$,61!$='g!$<wC!#4A$y!#h5$!#98%f2!#9:%!%n+&!$c9'5]!s@$f5O2S6!#8u%62Q!%l'-!#bw$f8!#D#&!&#u%I!#9_+]!${y&62!#9x$!#9GL!s+$!$=<$!#cI0;p+03OO2Q1|Q1~!%oO+p,2gq!%ou,+03N!sQ$p+02Jp+03M!$d2+!#Sj%!sK+MO2!#uc8NO2O2ei2I2H!$+Y$Ii2J2H!#Yn$Ji2K2H3!s2$Ki2L2H2!s2$Li2M2H!x/%Mi2N2H!xA%Ni2O6__sat!#;C$O!#;I,?Q5H!#K/l!zZY!#E:+w!#Yg463!{a+63!#X%[!#Wq$4i!#Wj$!#JT'f3O2S6!%M?$<f3!$DB$!#WbC!$C$%!#Wf/A!#^R5@Q5G!vz~!vzRt!vz65!vz,5!vzb!#D`$U!#[m&Q11Q!vw/U!vwH!$Q9$!vw0@!vw6AQ5F!#{]Q5|!#=u5!$Q&$S66!#=z%S67!s^&!s/+!#?M3!s^$eO3S68!s\+9!s\'9!tE65l!sN+:!sN'!s/7!#?F,!s$/!#?R=!#O^$5c!#>tD!#:HP!#>4FQ!#KC&6;!sVBU!sV$|!#MQ,!#>9[3x!#ej'!#P,,!#?0^!#>:%GO2S6<O3S6=Q3JQ4e!#NFH!uQ$6<!#>u/!#Qe|3x!tdH!$o,%!#Qb5!#@Uh[Q3O!#?{2!#?2$!$$0`S6>!#?$61!#>s/KO3S6?!s6&3Q!&#y1!$#o%f2!s:/2!xM&@!sG&PO2S6AO!s{'3!%~H,!#8f+!#R%,!$nG$1!#?`+!#>M$f2O2S6Bf7!sP&H!s7%C!sl,t!#@S$D!s3$uf3!#?o5!#?uH4S6Ef0Q5!%3:&!%o9+!s-%!#6//1[p+03Bp+03FO9!#693BQ5E!#:206>Q!t,52e!#@i$eb!t'1W!t'@CQ5D!#7>?!#5t'66!#5i%F!#5W&F!#695!#6a,G!sN'!s/'!#_3'!s/8!#6KH4zf1Q!#^aF!|1:6;!#4+W!$xX$!#4p,!#Kj?!#4@$3!#3k,!~/Z!#]{B43!#3?~Q4[Q3N!#L<L!#]ka!$4_41Q6!&5K'<f3!#30,3Q!~{%3!~I$!~i,5\!sB$A!~[06Bf6O2Q!~G'6DQ!#]NU4!|~-p,2gl!|t1V!|t-!#]L1zO4!s$A!$FI+!$Ee%3ei2P4KDC!$K\$Pi2Q4KC!s4&!%F8$2n210100001012!s/$0!$ou$:i2R4KE!sT&R!sT+1!sT;S4KB!sT&S!sT'0!sT<T4KA!sT&T!sTEU3k!sS&U!sS%i2V1x!sX112V000i2W1!$Rl$Wi2X5KCFc!s_%Xi2Y5KB!s5'Y!uGEZ5KA!sU'Z!trE[4k!sT'[!sT7!tn%!ti'\2G!s2%\i2]1G!s1$]i2^5KCFs!sl%^i2_5KB!s5'_!u$E`5KA!sU'`!u$Ea4k!sT'a!u$C!tz%!tu'b5KCFn!sa%bi2c5KB!s5'c!tuEd5KA!sU'd!tuEe4k!sT'e!tuQf5KDFt!#35$fi2g5KC!s5'g!{eEh5KB!sU'h!tuEi5KA!sU'i!sUEj4k!sT'j!uLIi2k!u7$!v%%ki2l!to$!s5%l!w=Em!to$!sU%m!toEn4k!sT'n!w=Qo4F_gl!s`$oi2p4F_eb!s4$p!tsEq5F_lst!s5$q!sUEr3Fc!#8W$ri2s3Fc!vp%s!u#+!xL<t3!}d't!v&C!tUEu3Fs!tU%ui2v3Fs!tU%v!tUEw3!}9'w!wYEx3Fn!t5%x!sSEy3Fn!tU%y!sSEz3!|q'z!v+e{4F_sh!s4${!sTE|2C!$l,$|i2}2C!$l?$}!u%E~2C!$lq$~!t2D302C5pB0130!s~D312C4!sR$1!sRE22C!wV$32!sRE32C!wU$33!sRE42!#;5$34!wTd355F_res!su$5!sUE63Ft!uv%6i373Ft!uW%7!{1D383!#5#%38!uXE93!#3c%39!uYe:4F_lo!st$:!st=!#AV$f:f9O3ei3;3KF'pB213;i3<2E!y7%<i3=2E!uw%=i3>2E!uv%>i3?2E!uU%?i3@2E!u4%@i3A2HK!s2$Ai3B2HB!s2$Bi3C2HA!s2$!$tF$Bi3D1!s7%Do").
Qed.

(* [comment removed for export] *)
Lemma KS_chunk : forall A k, mb <= A -> A + k <= mb + msz -> 0 <= k -> (A + k <= UB - 16 \/ UB + 8 <= A) ->
  disjoint_from (WfS sp t UB gq nodes store lst eb gl) A k.
Proof.
  ltac2:(KReplay.run1z (kr_t_ASF_store ()) [] "#&V;p%1p%2p%3p%4p%5p%6p'2p'3g0000S10Q10g000NS11p,2mbf1O2Q11g003eS12f2!s7%2!sC$p,3mszO2S13!sL'2RS14f2O2g0030S15Q11Q12f4f3!s:$9:S16p,2UBg000jS17g001HS18Q!s%'g001mS19O1O1S1:O1S1;O1S1<O1S1=O2S1>!t<$!tT%UBQ17Q!sH%?O2S1@f4O2O2p,2KFg006Bg003JS1AQ1A!tr%7oS1Bp,2rcO1p,2lo!su$!s0$Q!tk$sp!sz$8!s%:<O1!s$/S1CO1S1DO1S1EO2S1FO2O2S1G!t?$Ag009WS1Hp,1tQ!sG%I!s=%:o!s:-J!tm%Q1Ep,1tO2S1K!uZ'!sJ+LQ!u-+O2S1MO2S1NO2S1OO2S1PQ!uZ'!u4@!s%6g004BS1QQ!s%Q8Q!uk%R!v-1!v4'S!s=7!s$;S1Tp,3res!xI,3res!u@LQ!s2:!s%/!tv&S1U!tD,VO1!s$ES1WO2S1X!wE/O2S1Y!xP+<G!s?$!{|$Q13O3S1Z!s@%=_S1[Q10!|B'!uHIQQ!{f'\!s,%]!t\/^!s3+!{h%O3S1_!xi'@Q13O2S1`!s7'3!yL1a!s>$!}N%3!z&%!s2$L!tm$!uO%b!sJ1!w^-X!sL-c!sL15nod!x-/!s6%!uf$VO1S1dO2S1e!sf-f!sc/store!sc-!s6$!vK1!wr&S1gO1S1hO2S1i!su-jO2S1kO2S1lO2S1mO2S1nO2S1oO2S1pO2S1q!|1L!{H+!{]8QQ1CO1!s$KS1rg00>9S1s!t}%1O2!tT$!y-%s!x2%1Q12Q!sH+!tn$^O1S1tO2O3!u'-9O1p,2gqO2S1u!s>'2!sm,!sC+v!sw0g00?F!#7W$Q!#6#$wO2S1x!w9&x!#3:R!v57!~PRyO2!s$'S1z!wa'H!yP,!yH${!#5&Q!x$5!|J$S1|O!tbF}!{-,S1~!tI'e!|Q020!tw+!zd&hO2S21!sT'}!{5,S2!v}%i!sg13O2S24O2S25O2S26O2S27O2S28!u|-3ct!w\%UO1S29O2S2:!t1-3ctxO2S2;!|A'!sV$!sN%<!t=1=O2S2>O2S2?!}i'!z<&p,3lstQ14O3!s7%g00?cS2@!s?%O1Q1?O3!zm&!#7=-EO2S2A!sL&!sE0!sv$7Q1RO1S2BO2Q1XO2!{R&!s~-2BO3!xj&2C!td42eb!tc-!s^$2eb!t]32A!s=%!tN/2ebQ!tE7!se%!tD/D!tA$!t>&gl!t>&!t#,gl!#4=+2gl!s|,!se%!ux$FO2S2GO2S2HO2S2IO2S2JO2S2KO2S2LO2S2Mg00A<S2Ng00BMS2Og00Bm!~X$0O2S2Pg00CMS2Q!s9%Q1Fp,2spO4Q2OQ2PQ!s?,7!{L1!s/28!{[1!{j+\O1S2!#;A&2!}Y2S2T!s73U!|x4!st$!sO5V!tqB!tz2Q!tn92!#>|7!t:3W!tc9!t%6!sD;!#<=$2XO1S2Y!s}'ZO1S2[O1S2\!tL?]!wSN!tE2!uu4!tP%^!t==O1S2_!s1,`!t9-QQ!s@/a!tdK!wO88Q2!#7UAS2b!w<7!uQ;!uu/!yH%!u[@!s$/S2c!uB6!#Fx%!tP-!x#'O1S2dO2S2e!sL7!tX,!xb&f!t8/gO2S2h!t=H!uX0!#Ik'S2i!s1,jO2S2k!sc5QQ!sL/lO2S2m!uYI!zG+S2nO2S2o!th8QQ2[!uL/pO2S2q!uLN2Z!se,O1S2rO2S2s!sV/!yU2!#<+/S2tO2S2u!t?6>Q1@!s=6!#@s+v!sD4!#>/+e!sB7!#<R%i!sB6!#9c$!#9l&!#9T+O2S2!t672eb!#8s+!#8c&O2S2w!sS7gl!#8J'1?O2S2xO4g00CmS2yQ2PO1O3!s$AS2zf7f6O3f0Q1GQ2MQ1AQ1PQ2LQ2NQ2zf;f:!sC%!#Nz$IQ1O!sC,?f>O3pB1000f0!sC&1AQ1JQ1N!sL,CfB!sL/!sC$1AQ1KQ1M!sL,GfF!sL/!sC'1AQ1YQ2K!sL&KfJ!t]%!s:$1AQ1qQ2J!sC&OfN!sC%!#Gk$ZQ1p!sC,SfR!t-/!sC$1AQ1_Q1o!sL,WfV!sL/!sC$1AQ1`Q1n!sL,[fZ!sL/!sC$1AQ1aQ1m!sL,_f^!sL/!sC$1AQ1bQ1l!sL,cfb!sL/!sC$1AQ1cQ1k!sL,gff!sL/!sC$1AQ1fQ1j!sL,kfj!sL/!sC'1AQ1zQ2I!sL&ofn!vE%!s:$1AQ28Q2H!sC&sfr!sC$!#Cn%{Q27!sC,wfv!t-/!sC$1AQ1~Q26!sL,{fz!sL/!sC$1AQ20Q25!sL+p+01@f~!sO-!sF%1AQ21Q24!sO0Dp+01C!sR/!sI$1AQ22Q23!sR0Hp+01G!sR/!sI'1AQ2?Q2G!sR,Lp+01K!uf%?!sF$:Q2>!sI0Pp+01O!su/!sI$1AQ2;Q2=!sR0Tp+01S!sR/!sI'1AQ2CQ2F!sR,Xp+01W!tI%!s@$1AQ2DQ2E!sI,\p+01[!sI%DQ2Eg00DMS2{!#G]%!w@$!#Y?S!s%=Q!s%:!sA>!s%-!#:a-!s$1S2!#7?'S2}!sL;!s$E!#JO0~!ur$!s8'!u|~!u|&QQ2!#N\E!s$CS30O2O2S31p-0!s%/Q10Q2yg00E`S32O1g00FLS33Q!s3'lS34Q10f1O2S35g00GJS36Q10!sE$GhS37g00HLS38!s;'I7S39g00IVS3:Q3:g00J6S3;g00JVS3<Q!sQ&Q39Q!sG$Q!sB$K:S3=!sB7f3O6S3>Q!s`9!s=<!sr94O6S3?!s[R5O6S3@Q!u1=^S3A!sB:LBS3B!#PM$LmS3CQ10!#P2$3Dg00MPS3Eg00N7S3F!sA$9O2S3GO4g00NZS3HO7!td;6O6S3IO7O7!sJ=7O6S3JO7O7g00O:S3KQ3:O1Q!t}9Q!tx$Q!ts&4O2S3LQ3EQ3GO4Q3HO7S3MO8g00O\!se,;O2S3Ng00P>f0f2g00Q0g00QJS3Og00QjS3P!#P~$!s6$RJf0f2O2Q3PO3dg00S6!t<%f1O3O4S3Qi204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123i244__p!s4%4i254__p2!s4$5i264__p3!s4$6i274__p4!s4$7i284__p5!s4$8!|461Af!#5Q$Af2Q1Af!#\g'Ef0O2!#jx$O2f5O2!#Rz%4!|B%R!#7<$pB1123!s+$4!s+$5!s+$6!s+$7!s+$8f0Q2LQ1MQ1JQ1IQ1Gp,1tp,2KFO7i297__arith!um$9!t2%!#j0%3Sei2:1H!sA$:Q3SQ!#7U+!~R$!#EC%2OQ32g00SUS3Tg00TAS3U!z[%TjS3V!s1%USS3WQ3Wg00V2S3X!#3H$YO2S3ZQ!sV$Q!sQ$Q3WQ!sD$2S3[!s9'XO2S3\O3O3S3]g00VQS3^O2Q2yQ32O1O3S3_Q!#3g+W=S3`!s_$4Q1!y/$S3af!s@$[S3b!yz$O4S3cQ!#3|%Q37!~eP?!{RB!}+%!#Re%2S3d!{W$!{h$30O2!{_&O7S3eQ!|L+!tQ:!t7>g00X9S3f!s~$GQ3DO3S3g!t:$d!t2&Q!}SIg!to,!#9tk!s%YgO1!s$uS3hO2S3i!w?'8O8Q3NQ3Q!~m%!~a%!~X%!~P';4__x!s4%;!~V%S3j!{[,!}h%1f1Q!#;L&k!#]S$f1Q1EO2f!}h'2f2!#7A%lQ3hO2!}p+!}v1;!}|%S3mf0Q2~!#>L+p,1tf1p+01IO5!}\-L!st$S3ne!}V'ng00YCS3!#u=&p+01Qf1f0O5g00ZcS3p!u3+!#3n&4f0!tv$f!xf%9!#py%3q!sG'LQ12!y%K!#AG>S3rg00[=S3sf0!u1&tO2S3u!vF%3sQ1Tf0O2S3v!#4-$!tW%wi2<1k!wG$<S3xO2Q!u<%3x!#E2+cp+01b!#I}$0Q3w!uV&3R!wg%!uO0y!uO03rQ3sf1!t^&zO2S3{!t^/!}s$|!t^'!t@,gp+01f!t@%!vg'!#}&$f3!t>1}!t>64!t>&~O2S40!t>/4O2S41!t>+!sa55!sa%42O2S43!sa/5O2S4!#7a%!tw,kp+01j!tw%!sp17!sp$O2S45!sm/8O2S46!sm'!#8>,Q3jQ!z[>W!z[+!zP2[Z!zM-[f0O4Q!zF/!z$&K!ub029Q3!ux&!tf%}f0O2!y,,O2S47!y&&48!y&+48!uo+21p+020!y&'47!t:$y!t::z!t:11!t:/!sy,5p+024!sy$!xE&!sp5~!sp14!sp0!sY842!sY15!sY,!tI,9p+028!uD%!tC5sf8!y,&9!sr18!sr-!s[59!s[&:!s[19!s['!tM,=p+02<!y\1!sj%;!y\&!sg/<!sg,!#>n0!s%8Q10!#=]&!#=X&Q35!#=/Z>!#=I>!s@:!#HR:Q3I!s@<J!#JWh8O6S4!s[=!#GvE}O2S4<!#Gv04=!t>;9O6S4>!#IR>:O6S4?!#Iv$!#I|&!#?$&M!#;|B!#;n$!#G>$!#G6$!#G-$!#F~$i2=4__p!s:%=i2>4__p!sB%>i2?4__p8!s4$?!yB?!#GY%!#GV+f4Q1Af!#t|$Af6!{O'}f0O2S4@f7O2O2f8O!#{C'O2Q!#GgN!s+$=!s+$>!s+$?f0Q2HQ26Q1{Q1zQ1qQ1YQ1PQ1G!#e1&!#H-$:!#G{0!#{/'4A!#5x&4A!#Gz9!#FM+Q!#E|E!#Ds_Q!#Dn+!yi%dO2S4BO3S4C!#DyU!s[&!#BIL!#BA-!uw-!#B,,d!#B,2!tp$D!#B,E!#:M3!wJ%f1fr!#B'/e!#5a%E!w_+EQ3o!$%P,fy!#B#$!#:Z6!sf%!#@V&v!xW,O2O2S4F!#:G&G!#:G+!#_N+2Dp+02C!#:G'F!#:G,!t#%!#?w&|!t#/!sf,Hp+02G!#:4-!s]$!#?>&41!s]0!sF,!#>{%4!zW-!s{,Lp+02K!#8?'eQ!#>c&46!sU/!#8,E!}r0!#86~!#86~!#86L!#7s<4!u%<4!#\$R;O6S4H!su<!#8L;<O6!#7}-!sK9=!sK/!#8Lm!#8D$!#8<$!#84$i2@4__p9!s4$@i2A5__p10!s5$Ai2B!s5$!#Yj$B!yuH!#8iEf7Q1Af8Q1Af9Q1AQ4@f:!#8f+f;!#8tm!s+$@!s+$A!s+$B!#9-%3Q21Q20Q1~!#977store!#97$=!#971!$4T&4I!#4V'I!#97~!#97YhO2S4JO3S4K!#97VK!#97sh!#972!tp$L!#97W!wJ$f1fx!#97/i!#97%M!w_+M!#97$!$9h&f|!#97?i!#970!xW&!#97$N!#97&O!#97+O!#7R+Sp+02R!#97'N!#970i!#970!t#+!sf,Wp+02V!#971i!#970!s],!sF,!#97-!$D<&!s{+[p+02Z!#97'i!#970!sU+!#97H!#91~!#91~!#919!#Ig=!#91S=Q!#H{$Q4H!#7\-!#7^~?!#7V$!#72\!#Hr%!#72$Q4@!#Hj$f9!#6z-!#6|if0Q2GQ2=Q2:Q28!#6j33ctx!#6h$;!#6h0!$C3%4P!~,+P!#6f~!#6fX29O2O3S4Q!#6cVQ!#6cr29!#6c129O2!#6`V3ctxf1f{!#6^-2<!#6^%R!wW+RQ3o!$Gk'p+01@!#6_>2<!#6_/!xN%!#6]$S!#6]&T!#6]+T!#4x+bp+02a!#6]'S!#6]/2<!#6]/!s}'!sd,fp+02e!#6[02<!#6[/!s[+!sD,!#6Y,!sD%!sw,jp+02i!#6W&2<!#6W/!sS%g00]:!vm$!$X-&p+02I!#__8!$Kc$2mbO2S4U!s9&3v!s9&!sI'3!v\&a!}T'S4V!vU'W!vU,W!tv,op+02n!vU+V!vU,!t4,|!t45{!t4-!ss+33p+032!vd-!sj+41!sj4!vz%!sj'!sS04!sS53!sS+!t=,7p+03!$8U$!sb,6!sb4!#dy$49O2S4X!sm,!uS&sQ1Tf!sB$Y!s`;!#__%a!tJ/;p+03!$9\%!sl';O2!si:3sf<!#_h,a!sH8=!sH/!t8,?p+03>!#=9'!sW-?!sW/g00^ZS4Z!$[C&2p+03Bp+03AO2S4[Q1FO2!$ef$sp!sB$!u|+!sW$4[Q2U!sH$Q2V!sF+S4\!sI1W!sI&]!sI-]!sI1`!sI&a!sI-^!sI1b!sI&c!sI-_!sI1!$]K%2h!sI-`!sI1k!sI&m!sI-a!sI1!$hR$Q2q!sI-b!sI1!$_A%2u!sI-c!sI0!$j7'@!sI-d!sI1!$Bg&!sP&v!sP-e!sP/!$`^1e!sN-f!sN2!$`I-i!sN-g!sN1!$V%&1Q2!tD/h!sL1!$T~%1Q2w!sK-i!sK2!$TJ&2x!sK-jg00_5S4kO2S4lO2S4mO2S4nO2S4oO2S4pO2S4qO2S4rO2S4sO2S4tO2S4uO2S4vO2S4wO2S4xO2S4y!#D~4!#5C&!s%12OQ32Q3T!$#[3WQ3YO1S4zO1S4{O2S4|!sJ04zO2S4}Q3]O3O3Q!$#g0!#>D+!$#_$!$#e,4O2S4~f2!s5&6O2S50O4S51f1!sO05O2S52f3!s5&7O2S53O4O4S54!#?AC!#>wE!$#|$:O2S55!s4&2XO2S56O3S57Q3E!sJ'\O2S58!#gv&59!#@EC<!tcU58!t?,2fO2S5:!#@Q'!s^@:Q3Eg00_QS5;!uN-!$PO%2S5<!$%@$5=!$&F'!#BUidO3S5>Q3EQ57!v;+?!t''g00`4S5@!v%V!sz%!t~'Q4>!#Bq$!#BsHi2C4__x!s4%Ci2D4__x!#IF$Di2E4__x!#IN$Ei2F4__x!#IV$Fi2G4__x!#I^$G!#Ca2!s%31Q12f3!{3$5A!zi%B!#9c$f6f7!~=$f7Q16f3Q1EO!#94%!#D9$!#{a$2f5!{b%CO2!~z&5AQ16f5!sW&f:!#DZ3!#D`6C!s+$D!s+$E!s+$F!s+$G!#D~'!#:',DO2!$xw%!#E7,mszp,2mb!sL+C!sQ$p+02Tp!#<r&A!#J2&!#EG&ZQ4\Q4y!#I~E!~1%!$3,$f1Q3aO4S5D!}x`!#rA$5<!z4+E!{9`5!#s815F!su+!z~;?!#t=F2VO2!t$0!#Jy\11!#|y%S5GQ11!%$X$S5HQ15f4Q11Q2Vf!y|$!#J}C!#@D'D!xZ$O2S5IQ2U!#B3%!s?$f!xa$B!#K9&!xa-]Q4x!xaE!xLE!wwE!wJl]!wJl5GQ!w7/]!w7M5IQ2W!w$I^Q4w!w$~!w$wa!w${a!w$Q`!w$I_Q4v!w$~!w$wc!w${c!w$Qb!w$I`Q4uQ!#;x1!#E>1!#D{+ZQ3\O3S5JO3S5K!#Dv%!sS:4}Q3[O3O3S5L!#EH1O3S5M!#EM7!#EC$!$E}&!#E;'!#E1$!$F<'5NO4S5O!xcD!#@^V7!#:L1P!#B@F!#C>%!sa$5!xf+S5Q!z4D?!#;S`5!#;S1R!{'D!#CSD!uI,!{7%dO2O3!#F^G!s`3gO2!v3%!{s2!{uNC!s+$D!s+$EQ!zf2!#Bi&f2O2S5SQ11Q3lf3O!s5$T!#CJ%1!sD%U!%=r$5O2S5VO2S5WQ11f5!sC%X!#C\,2f5!uj%!#D3&5!u?$!s}%!#CkRf0!#C;/1t!}=$!#C?&2Op+03@!#C:$8S5Y!}T%!}N$aQ4t!uf3!|C-!{dF!z;f!yfxj!yf\l!yf~!t8$TQ5WQ!x|5j!x|1l!x|[Q!xP0bQ4s!xP~!xP~!xPCn!xP\p!xP~!xP?n!xP1p!xPicQ4r!xP~!xP~!xPCr!xP\t!xP~!xP?r!xP1t!xPidQ4q!tJ,!#~$3!#@h$af1!#^V%3!$^?$!#@Eu!#Y}$;!w201=!wl[1?O2S5Z!wo2S5[O7S5\!yf,\!w|O!wm-5!wO&0!%TR$6f2!t{%!#Yn'!tP$f0!s9%!x7%U!#Z@%!sN/3!sN%1!x70!x'2f0p,2UB!#<g/3>O4!x4-eQ4p!#eXH!xV&!$fu%`XS5]!#ec6!s%$4{O1S5^O1S5_O1S5`O1S5aO2S5b!sZ05^O2S5cQ5KO3S5dO3Q5]Q3\!#Gy'g00aD!s-&m!s]$hO2Q3\O3!tI95aO1S5eO1O1O2!t81e!s7'g00ig!s-%jP!s-%k1!#bd%Q5b!t%+5cQ4}!%,=+Q3^O!#u7%!#gd@!#gA,8O2f4!#IJ,2Q50!#IQ,!sQ/9O2f5!sQ-3Q!#gk$!#ghe56Q58O3S5f!#4}+!{R%3rO2g00bVS5g!s6$!#ej':!#ej$hQ3i!uu$!|W'!#I#^g!tG,1TO2Q5h!#JU%6!t,K!#h~U!t>&r!#QP$!#h{,!#irV<g00X\S5i!vx':!t-'t!#3u/!$1m9H!u8Y!#4N&55O3S5j!#:2,:!wx';O2O3S5k!#5GG5k!si$!u/%y!$nV,!$3J27!#73[f!yGh6!#7%/!#=ae!#R:,l!sVBj!#=>5S5m!#=E^!s+$!$O~$Gi2H4__x!$6f$Hi2I4__x!$G:$I!s+$4!#7-A11Q5VQ!$$P$1Q4Yf5O!$#+'rf8!s3&[Q10f4Q12f8Q!%WJ'f;!sO&5V!s@$f9O2S5n!sp%5nQ!%UI-!#?-+7f8O2S5!#|1$f8f4!#:=+C!#uK$p!s3$o!$zV$!#?<-S5q!#?QR!s+$!#m8-H!s+$I!s+$4f0Q1ufCQ1w!%Y1+!#m80gq!%Yb,!#mB'f3f7p+02!s4$A!#[]$?!#;S$!s+$!#[]$fQ4o!w53!#F9P!z_9!#YFK4BO3S5rQ!#YI0!#G5~!#G5&!{}DrQ!#Wy~Q!#Wo$4D!#Ev$!#FL+5B!#F='1d!#W7i!$`B%!#W;/G!#W;-!#A\,gQ4n!y%~!y%FJO3S5s!y%~!y%\s!y%~!y%,L!y%?h!y%k!$T4$!y%0F!y%:hQ4m!$v%0!u23!s%$!$-675`O2S5t!s:1_O2S5u!#ES+5J!#gT$v!#ER%S5w!st&!s/+!s}+5tQ5L!$-\'!sB2uQ5d!$-x3!#FS&!{$'4!#{/f!#COJ!#=X:!#BrWQ5iQ3L!#=o'x!sVB5Q5iQ5Z!|R-!#Br\:!#iq+<!#E/^!#V#2BO2S5yO3S5z!#Ct0!#C:$WO2S5{O3S5|!#CwH!uj%y!#Co/!wj[!t7@f!#H31!sS@|!yJ0!#Cg-!#BEkS5}Q!}M8!$$6$!#@R&!#A`&3Q14O3S5~!#Ap+!%jw0f7!%1]$!s:03!ww%60!sG&WO2S61O2!sk+!%iF+!#UU+6f7O2S62!#C1$1!#C%%WO2f6!#5>$!#Ai_S63f0!%lt$!#57,!%Yr,!s-%!#AP,;p+01[p!$lt%!#AS&<!#AS3iQ4l!#5M05}Q!t<=2ebO1!s,$!t:3W!t:EjQ4k!#6aB!#5C'5v!#5|$64!s:&!s/+!#5`/!#5|45d!#5q@!#w,%1f1Q5NO!#5~g5!#5~`5x!#3l^8!#4c6!}_@!#43-8Q5{O3S6!#?k+!u=]9!tFA65!#@}~!#@}<5[!#@S&!#43bQ!#4#:3!~i%5!%zZ'2f6!#3`,1Q!#3S$6!~p$!#3A+!#My$61!%IQ+5AQ6!s1%f7!#4}&!sL%!#4:$?!%I~&!#3T7!#3`O!~A6p,2gl!~73V!~73!$<@/g00h:O4!s$A!$Qe+!$Q%%3ei2J4KDC!$rw$Ji2K4KC!s4&Kf1f0O2n210100001012!s/$0!$s\$:i2L4KE!sT&L!sT+1!sT;M4KB!sT&M!sT'0!sT<N4KA!sT&N!sTEO3k!sS&O!sS%i2P1x!sX112P000i2Q1!$^6$Qi2R5KCFc!s_%Ri2S5KB!s5'S!uGET5KA!sU'T!trEU4k!sT'U!sT7!tn%!ti'V2G!s2%Vi2W1G!s1$Wi2X5KCFs!sl%Xi2Y5KB!s5'Y!u$EZ5KA!sU'Z!u$E[4k!sT'[!u$C!tz%!tu'\5KCFn!sa%\i2]5KB!s5']!tuE^5KA!sU'^!tuE_4k!sT'_!tuQ`5KDFt!#3{$`i2a5KC!s5'a!{eEb5KB!sU'b!tuEc5KA!sU'c!sUEd4k!sT'd!uLIi2e!u7$!v%%ei2f!to$!s5%f!w=Eg!to$!sU%g!toEh4k!sT'h!w=Qi4F_gl!s`$ii2j4F_eb!s4$j!tsEk5F_lst!s5$k!sUEl3Fc!#9E$li2m3Fc!vp%m!u#+!xL<n3!}d'n!v&C!tUEo3Fs!tU%oi2p3Fs!tU%p!tUEq3!}9'q!wYEr3Fn!t5%r!sSEs3Fn!tU%s!sSEt3!|q't!v+eu4F_sh!s4$u!sTEv2C!#fO$vi2w2C!$Si$w!u%Ex2C!$TK$x!t2Ey2C!$U,$y!s~Ez2C!$Ug$z!sRE{2C!wV%{!sRE|2C!wU%|!sRE}2!#;5%}!wTe~5F_res!s5$~!sUD303Ft!uv$30i313Ft!uW$31!{1D323!#5#%32!uXD333!#3c%33!uYd344F_lo!st$4!st=!#AV$f6f5O3ei353KF'pB2135i362E!t\%6i372HK!s2$7i382HB!s2$8i392HA!s2$!#n0$<i3:1!s7%:o").
Qed.
End Kinds.

(* [comment removed for export] *)
Lemma aheap_pres_freeS : forall (CI : list (Z * Z)) sp t mb msz UB gq nodes store res ctx lo lst eb gl (LB : list ablock) m m',
  kfactsS sp t mb msz UB gq nodes store res ctx lo lst eb gl ->
  Forall (fun iv => AddrAU.img_lo <= fst iv /\ (snd iv <= ADEPOT_LO \/ ADEPOT_HI <= fst iv) /\ snd iv <= AIMG_HI
                 /\ (snd iv <= (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x2d8)) \/ (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x398)) <= fst iv)
                 /\ (snd iv <= AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE \/ (addr! (AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE +0x81030)) <= fst iv)
                 /\ (snd iv <= AddrAU.d__ZN11__sanitizerL30internal_allocator_initializedE \/ (addr! (AddrAU.d__ZN11__sanitizerL30internal_allocator_initializedE + 4)) <= fst iv)) CI ->
  munch (WfS sp t UB gq nodes store lst eb gl) m m' -> wmono asegs m m' ->
  (forall b, In b LB -> disjoint_from (WfS sp t UB gq nodes store lst eb gl) (ab_addr b) (ab_size b)) ->
  (forall cls FA sz, In (mkABlock (ABFake cls) FA sz) LB -> forall a', FA <= a' < FA + sz ->
       disjoint_from (WfS sp t UB gq nodes store lst eb gl) (shad a') 1) ->
  aheap_pres CI LB sp m m'.
Proof.
  intros CI sp t mb msz UB gq nodes store res ctx lo lst eb gl LB m m' KF CIOK MU WM HBK HFK a Ha CL.
  split; [| intros Hw; apply WM; exact Hw].
  apply MU. rewrite wa_unsigned by exact Ha.
  pose proof KF as KF'. destruct KF' as (F_lo & F_t & F_res & F_ch & F_sh & F_ns & F_ctx & F_lst & F_eb & F_gl).
  destruct CL as [ST | [CIa | [BLK | SH]]].
  - eapply disjoint_outside; [eapply (KS_hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF a 1); lia | lia].
  - destruct CIa as (iv & Hiv & R). pose proof (proj1 (Forall_forall _ _) CIOK iv Hiv) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6). cbn [fst snd] in *.
    eapply disjoint_outside; [eapply (KS_img _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF a 1); first [clear -Q1 Q2 Q3 Q4 Q5 Q6 R Ha; unfold AIMG_HI in *; lia | unfold AIMG_HI in *; lia] | first [clear; lia | lia]].   (* [comment removed for export] *)
  - destruct BLK as (b & Hb & R). eapply disjoint_outside; [exact (HBK b Hb) | lia].
  - destruct SH as (a' & Ha' & ->).
    pose proof (shad_div a') as SD. pose proof (shad_div ATOP) as SDs. pose proof (shad_div mb) as SDm. unfold ASHOFF in *.
    destruct Ha' as [ST | [CIa | FK]].
    + eapply disjoint_outside; [eapply (KS_shad _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF (shad a') 1) | lia].
      all: unfold AIMG_HI in *; clear -ST SD SDs SDm F_sh F_lo F_ch; Z.div_mod_to_equations; lia.   (* [comment removed for export] *)
    + destruct CIa as (iv & Hiv & R). pose proof (proj1 (Forall_forall _ _) CIOK iv Hiv) as (Q1 & Q2 & Q3 & _). cbn [fst snd] in *.
      eapply disjoint_outside; [eapply (KS_low _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF (shad a') 1) | lia].
      all: unfold AIMG_HI in *; clear -R SD Q1 Q3; Z.div_mod_to_equations; lia.
    + destruct FK as (cls & FA & sz & Hin & R). eapply disjoint_outside; [exact (HFK cls FA sz Hin a' R) | lia].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition xfreeS (X : aconc) (app : bool) (k24 : Z) : aconc := if app then X else xbatch X k24.

Lemma xfreeS_free : forall X app k24 c', xc_free (x_cls (xfreeS X app k24) c') = xc_free (x_cls X c').
Proof. intros. unfold xfreeS, xbatch. destruct app; cbn; [reflexivity|]. destruct (Z.eqb_spec c' K_BATCH_CLASS) as [->|]; reflexivity. Qed.
Lemma xfreeS_cache : forall X app k24 c',
  xc_cache (x_cls (xfreeS X app k24) c') =
  if (negb app) && (c' =? K_BATCH_CLASS) then removelast (xc_cache (x_cls X K_BATCH_CLASS)) else xc_cache (x_cls X c').
Proof.
  intros. unfold xfreeS, xbatch. destruct app; cbn; [reflexivity|]. destruct (Z.eqb_spec c' K_BATCH_CLASS) as [->|]; reflexivity.
Qed.
Lemma busy_of_xfreeS : forall X app k24 c' k',
  busy_of (xfreeS X app k24) c' k' = if (negb app) && (K_BATCH_CLASS =? c') && (k24 =? k') then Some (bbatch k24) else busy_of X c' k'.
Proof.
  intros. unfold xfreeS. destruct app; cbn [negb andb]; [reflexivity|]. apply busy_of_xbatch'.
Qed.
Lemma In_xfreeS : forall X app k24 y, In y (x_busy X) -> In y (x_busy (xfreeS X app k24)).
Proof. intros X app k24 y Hy. unfold xfreeS. destruct app; [exact Hy|]. apply In_xbatch. right. exact Hy. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Section S.
Variable DI : ADepotIface.
Variable AFK : alayout -> list ablock -> amem -> Prop.
Hypothesis HL : ahole_laws (AHQ DI ASEC_of AFK).
Variable CI : list (Z * Z).
Hypothesis CI_OK : Forall (fun iv => AddrAU.img_lo <= fst iv /\ (snd iv <= ADEPOT_LO \/ ADEPOT_HI <= fst iv) /\ snd iv <= AIMG_HI
  /\ (snd iv <= AINSTANCE + 728 \/ AINSTANCE + 920 <= fst iv)
  /\ (snd iv <= AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE \/ AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE + (AddrAU.dz__ZN11__sanitizerL26internal_alloc_placeholderE - 16) <= fst iv)
  /\ (snd iv <= AddrAU.d__ZN11__sanitizerL30internal_allocator_initializedE \/ AddrAU.d__ZN11__sanitizerL30internal_allocator_initializedE + 4 <= fst iv)) CI.

(* mmap-port (store_rec): store_freeS generalised over the recycle mutex byte [qmb] and the bound [B] on the state after
   the drain, from the walk's memory effect alone (AQDrainKit2.free_mem_post). store_freeS (below) is it at (0, qnum);
   the secondary store_rec is it at (1, qnumR) *)
Theorem store_freeS_gen : forall (qmb : Z) (B : astate -> Prop)
         (L : alayout) (RNG : footprint) (sp : word)
         (m : amem) (st : astate) (LB : list ablock) (X : aconc) (Q : qconc) (p : aptr) (mb ms n b1 ctx A lo k24 : Z)
         (stj : word) (chunks : list word),
  let ch := CSec mb ms n in
  let hm := mb + 6128 in
  let st1 := set_live (delete p (a_live st)) st in
  let st2 := st_enq st1 ch in
  let ek := ek_of L st X Q n k24 stj chunks in
  let g := g_of L st Q (ek_delta ek n) in
  alayout_ok L -> arng L RNG st -> AREP (AHQ DI ASEC_of AFK) L st X m -> AQUAR_at L st X Q m -> ablocks L st X LB -> AFK L LB m ->
  (a_live st) !! p = Some ch -> In (HB p A n) LB -> n <= Q_MAX ->
  rw_cells asegs m hm [C1 (Z_to_bv 8 2); C1 (Z_to_bv 8 b1); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n); C8 (Z_to_bv 64 ctx)] ->
  0 <= b1 < 256 -> Z.land b1 3 = 1 -> 0 <= ctx < 2^31 ->
  (enq_is_app st = false ->
        nth_error (xc_cache (x_cls X K_BATCH_CLASS)) (Z.to_nat (c_count (get_cls st K_BATCH_CLASS) - 1)) = Some k24
     /\ busy_of X K_BATCH_CLASS k24 = None /\ 0 <= k24 < ndist st K_BATCH_CLASS
     /\ ~ In k24 (map qb_slot (q_loc Q ++ q_glob Q))
     /\ junk_at m (abatch_addr L k24) 8192 /\ fill_at m (shad (abatch_addr L k24)) (shlen 8192) 0xfa
     /\ a_cinit st = true /\ 0 < c_count (get_cls st K_BATCH_CLASS)) ->
  B (st_after st2) ->
  ek_pre ek RNG (al_t L) (Z.of_nat (length (a_qloc st))) (qlast L (q_loc Q)) n hm m ->
  ATOP <= lo -> lo <= bv_unsigned sp - AFREE_STACK ->
  forall m',
    free_mem_post qmb DI L ek g sp (al_t L) hm n
                  (Z.of_nat (length (a_qloc st))) (qfirst L (q_loc Q)) (qlast L (q_loc Q)) (a_qloc_bytes st) b1 ctx m m' ->
    aheap_pres CI (lb_remove p LB) (bv_unsigned sp) m m'
    /\ AHEAP_mb qmb B (AHQ DI ASEC_of AFK) L RNG (st_after st2) (lb_remove p LB) m'.
Proof.
  intros qmb B L RNG sp m st LB X Q p mb ms n b1 ctx A lo k24 stj chunks.
  cbv zeta. intros ALO ARNG AR AQ BL HFK LIVE HIN NQM HDR B1 B13 CTX NEWF NUMB EK CEIL LO m' PM. unfold AFREE_STACK in LO.
  set (ch := CSec mb ms n) in *.
  set (st1 := set_live (delete p (a_live st)) st) in *.
  set (st2 := st_enq st1 ch) in *.
  set (ek := ek_of L st X Q n k24 stj chunks) in *.
  set (g := g_of L st Q (ek_delta ek n)) in *.
  (* [comment removed for export] *)
  pose proof AR as AR0. destruct AR0 as (WF & RT & INST & THR & CLS & HQ & HS & HD & HRO & HRT2 & AVL & RT3).
  cbn [ah_quar ah_sec ah_depot AHQ] in HQ, HS, HD.
  destruct THR as (T0 & T40 & CACHES & CSTATS & STATS0 & UNW & TFS & TSH).
  destruct (freed_block_sec L st X LB p mb ms n A n WF BL HIN LIVE) as (EAu & _ & WFch).
  destruct (sec_wf1_facts' L mb ms n WFch) as (MAL & MLO & MCE & MSE & NB & RZ & MSB & MSAL & NMS & NS0 & SCL & NPR & N6).
  pose proof (ablk_lin _ _ MLO) as (ML1 & ML2 & ML3 & ML4). unfold AIMG_HI in ML1. pose proof (ablk_int _ _ MLO) as (kM & KAM & KBM & KEM & KCM & KDM).   (* [comment removed for export] *)
  pose proof SCL as (SC_t & SC_c & SC_r & SC_p & SC_n & SC_st & SC_f & SC_d).
  pose proof HS as HS0. destruct HS0 as (WFS & _ & SINST & PZ & SHZ).
  pose proof WFS as (_ & WP & WR & WL & WB & WF1 & WD).
  destruct (read_chunk_sec _ L st X m p mb ms n HS (Permutation_refl _) LIVE)
    as (order & i & b1r & cxr & uw & PO & NTH & IL & LENO & WF1o & WDo & U64 & JK & PER & CH & H1 & H5 & _ & _ & _ & HUW & UJ & S1 & S2 & S3).
  cbv zeta in H5, HUW, UJ, S2, S3.
  pose proof (alayout_t L ALO) as (TL1 & TL2 & TL3 & TL4).
  pose proof (alayout_ctx L ALO) as (CL1 & CL2 & CL3 & CL4 & CL5).
  pose proof (alayout_depot L ALO) as (DL1 & DL2 & DL3 & DL4 & DL5 & DL6 & DL7 & DL8 & DL9 & DL10).
  pose proof (alayout_stack L ALO) as (STK1 & STK2 & STK3).
  pose proof (alayout_space L ALO) as (SP1 & SP2 & SP3 & SP4).
  pose proof (ao_res L ALO) as RES. pose proof (ao_t L ALO) as OT. pose proof (ao_ctx L ALO) as OC. pose proof (ao_nodes L ALO) as ON. pose proof (ao_store L ALO) as OS.
  pose proof (aobj4_int _ OT) as (_ & _ & [kT TBND] & [jT TIMG]).   (* [comment removed for export] *)
  pose proof (aobj_int _ _ OC ltac:(clear; lia)) as (Ci & _ & [kC CBND]). pose proof (aobj_int _ _ ON ltac:(clear; lia)) as (Ni & _ & [kN NBND]).
  pose proof (aobj_int _ _ OS ltac:(clear; lia)) as (Si & _ & [kS SBND]). pose proof (ao_res_hi L ALO) as RHI.
  unfold aobj in RES, OT, OC, ON, OS. pose proof (ao_space L ALO) as RSP.
  pose proof (ad_t_res L ALO) as D_t_res. pose proof (ad_nodes_res L ALO) as D_n_res. pose proof (ad_store_res L ALO) as D_s_res.
  pose proof (ad_ctx_res L ALO) as D_c_res. pose proof (ad_ctx_nodes L ALO) as D_c_n. pose proof (ad_ctx_store L ALO) as D_c_s.
  unfold adisj in D_t_res, D_n_res, D_s_res, D_c_res, D_c_n, D_c_s.
  assert (D_c_t : al_ctx L + 65536 <= al_t L \/ al_t L + 4096 <= al_ctx L) by (pose proof (ad_t_ctx L ALO) as X1; unfold adisj in X1; clear -X1; lia).
  box DL7. box DL8. box DL9. box DL10. box D_t_res. box D_n_res. box D_s_res. box D_c_res. box D_c_n. box D_c_s. box D_c_t. box CL5.
  word_range sp SPR.
  set (UB := mb + 6144) in *.
  assert (EUB : UB = mb + 6144) by reflexivity.
  assert (EHM : mb + 6128 = UB - 16) by (subst UB; clear; lia).
  assert (UB16' : UB mod 8 = 0) by (subst UB; clear -MAL; Z.div_mod_to_equations; lia).
  assert (MAL8 : mb mod 8 = 0) by (clear -MAL; Z.div_mod_to_equations; lia).
  rewrite EHM in PM, EK, HDR.
  pose proof (rup8_facts n ltac:(clear -NB; lia)) as (RUP & RUP8 & RUPS).
  assert (SHGEO : shad UB = shad mb + 768 /\ shlen (rup n 8) <= ms / 8 - 768 /\ 0 < shlen (rup n 8) /\ UB + rup n 8 <= mb + ms
                  /\ (addr! (shad AddrAU.img_hi)) <= shad mb /\ shad mb + ms / 8 <= 17594332446720).   (* [comment removed for export] *)
  { subst UB. rewrite !shad_div, RUPS. unfold ASHOFF. pose proof (sec_facts n ltac:(clear -NB; lia) NPR) as (_ & _ & _ & RS1 & _ & NSE & _).
    unfold K_HIGH_MEM in *. pose proof atop_range as AR8. clear -MAL RUP RUP8 RS1 NSE NMS N6 NB ML1 ML3 MCE MSAL AR8. Z.div_mod_to_equations. lia. }
  destruct SHGEO as (SHE & SHL & SHP & UBS & SHLO & SHHI).
  (* [comment removed for export] *)
  pose proof AQ as AQ0. destruct AQ0 as ([QK MX] & [QC ABL] & [GCQ ABG] & (FL & IAS & IAM) & CP & NUM).
  pose proof NUM as NUM0. destruct NUM0 as (NB1 & NB2 & NF & NC & NM).
  pose proof CP as CP0. destruct CP0 as (LN1 & LN2 & _ & _ & ND2 & BSI & _).
  (* [comment removed for export] *)
  pose proof (st_enq_bytes st p (CSec mb ms n) L X Q k24 stj chunks) as SB. cbn [chunk_size] in SB. fold ch in SB.
  assert (CNT : enq_app st1 ch = None -> 0 < c_count (get_cls st K_BATCH_CLASS)).
  { intros E. destruct (enq_is_app st) eqn:EAx.
    - exfalso. assert (EA1 : enq_is_app st1 = true) by exact EAx. destruct (proj1 (enq_is_app_spec st1 ch) EA1) as [s Hs]. congruence.
    - exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (NEWF eq_refl)))))))). }
  specialize (SB CNT). fold st1 st2 ek in SB. destruct SB as (SB1 & SB2 & SB3).
  assert (ED0 : 0 <= ek_delta ek n /\ ek_delta ek n <= n + 8192) by (subst ek; unfold ek_of; destruct (enq_is_app st); cbn [ek_delta]; clear -NB; lia).
  assert (EBK : ek_b ek (qlast L (q_loc Q)) = qlast L (q_loc Q) \/ (enq_is_app st = false /\ ek_b ek (qlast L (q_loc Q)) = abatch_addr L k24)).
  { subst ek. unfold ek_of. destruct (enq_is_app st) eqn:EAx; cbn [ek_b]; [left; reflexivity| right; split; reflexivity]. }
  assert (EBB : ek_b ek (qlast L (q_loc Q)) = qlast L (q_loc Q)
      \/ exists kk, ek_b ek (qlast L (q_loc Q)) = abatch_addr L kk /\ 0 <= kk < ndist st K_BATCH_CLASS /\ ~ In kk (map qb_slot (q_loc Q ++ q_glob Q))).
  { destruct EBK as [E|[EAx E]]; [left; exact E| right; exists k24]. destruct (NEWF EAx) as (NK & NBk & KK & NIB & _). split; [exact E|]. split; [exact KK| exact NIB]. }
  assert (HMSEP : forall kk, 0 <= kk < ndist st K_BATCH_CLASS -> UB - 16 + 24 <= abatch_addr L kk \/ abatch_addr L kk + 8192 <= UB - 16).
  { intros kk KK. pose proof WF as WF0. destruct WF0 as (_ & _ & _ & _ & _ & PERC & _).
    destruct (PERC K_BATCH_CLASS (K24)) as (Q1 & Q2 & _).
    pose proof (slot_in_region L st K_BATCH_CLASS kk ltac:(rewrite size_of_class_24; lia) (proj1 Q1) KK) as (P5 & P4 & _).
    rewrite size_of_class_24 in P4. subst UB. unfold abatch_addr, aregion, K_REGION, K_FREEARR_OFF, K_BATCH_CLASS in *.
    clear -P5 P4 Q1 Q2 RSP SC_r MSB. lia. }
  (* g's fields by g_of (read_dkS's last two facts, which do not need the no-recycle premise) *)
  assert (GL : g_lst g = qlast L (q_glob Q)) by reflexivity.
  assert (GLST : dk_glst g (qlast L (q_loc Q)) = (if Q_CACHE <? a_qloc_bytes st + ek_delta ek n then qlast L (q_glob Q) else qlast L (q_loc Q)))
    by reflexivity.
  set (lst := qlast L (q_loc Q)) in *. set (eb := ek_b ek lst) in *. set (gl := dk_glst g lst) in *. set (gq := shlen (rup n 8)) in *.
  (* [comment removed for export] *)
  assert (BGEO : forall q, In q (q_loc Q ++ q_glob Q) ->
      aregion L K_BATCH_CLASS <= abatch_addr L (qb_slot q) /\ abatch_addr L (qb_slot q) + 8192 <= aregion L K_BATCH_CLASS + c_allocated_user (get_cls st K_BATCH_CLASS)
      /\ al_res L + 4096 <= abatch_addr L (qb_slot q) /\ abatch_addr L (qb_slot q) + 8192 <= al_res L + 137439023104).
  { intros q Hq. pose proof (slot_geo L st X K_BATCH_CLASS (qb_slot q) ALO WF (K24) (bslot_range L st X Q WF CP q Hq)) as (_ & _ & _ & Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & _).
    rewrite size_of_class_24 in Q2, Q6. unfold abatch_addr. unfold K_SPACE_SIZE in Q6. change (2^37) with 137438953472 in Q6.
    generalize Q1 Q2 Q5 Q6 RSP; clear; intros. lia. }
  assert (A24 : c_allocated_user (get_cls st K_BATCH_CLASS) <= K_FREEARR_OFF).
  { destruct WF as (_ & _ & _ & _ & _ & PERC & _). destruct (PERC K_BATCH_CLASS (K24)) as (Q1 & Q2 & _). lia. }
  assert (LSTF : lst = 0 \/ ((exists q, In q (q_loc Q) /\ lst = abatch_addr L (qb_slot q))
                            /\ aregion L K_BATCH_CLASS <= lst /\ lst + 8192 <= aregion L K_BATCH_CLASS + c_allocated_user (get_cls st K_BATCH_CLASS)
                            /\ al_res L + 4096 <= lst /\ lst + 8192 <= al_res L + 137439023104)).
  { subst lst. destruct (qlast_cases L (q_loc Q)) as [E0|(q & Hq & Eq)]; [left; exact E0| right].
    assert (INq : In q (q_loc Q ++ q_glob Q)) by (apply in_or_app; left; exact Hq).
    rewrite Eq. split; [exists q; split; [exact Hq| reflexivity]|]. exact (BGEO q INq). }
  assert (GDR : g_drain g = (Q_CACHE <? a_qloc_bytes st + ek_delta ek n)) by reflexivity.
  assert (GLF : (g_drain g = false /\ gl = lst)
             \/ (g_drain g = true /\ gl = qlast L (q_glob Q)
                 /\ (gl = 0 \/ ((exists q, In q (q_glob Q) /\ gl = abatch_addr L (qb_slot q))
                            /\ aregion L K_BATCH_CLASS <= gl /\ gl + 8192 <= aregion L K_BATCH_CLASS + c_allocated_user (get_cls st K_BATCH_CLASS)
                            /\ al_res L + 4096 <= gl /\ gl + 8192 <= al_res L + 137439023104)))).
  { subst gl. rewrite GLST, GDR. destruct (Q_CACHE <? a_qloc_bytes st + ek_delta ek n); [right| left; split; reflexivity].
    split; [reflexivity|]. split; [reflexivity|].
    destruct (qlast_cases L (q_glob Q)) as [E0|(q & Hq & Eq)]; [left; exact E0| right].
    assert (INq : In q (q_loc Q ++ q_glob Q)) by (apply in_or_app; right; exact Hq).
    rewrite Eq. split; [exists q; split; [exact Hq| reflexivity]|]. exact (BGEO q INq). }
  assert (EBF : eb = 0 \/ (aregion L K_BATCH_CLASS <= eb /\ eb + 8192 <= aregion L K_BATCH_CLASS + c_allocated_user (get_cls st K_BATCH_CLASS)
                            /\ al_res L + 4096 <= eb /\ eb + 8192 <= al_res L + 137439023104)).
  { subst eb. destruct EBK as [E|[EAx E]].
    - rewrite E. destruct LSTF as [Z0|(_ & FF)]; [left; exact Z0| right; exact FF].
    - right. rewrite E. destruct (NEWF EAx) as (_ & _ & KK & _). pose proof (slot_geo L st X K_BATCH_CLASS k24 ALO WF (K24) KK) as (_ & _ & _ & Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & _).
      rewrite size_of_class_24 in Q2, Q6. unfold abatch_addr. unfold K_SPACE_SIZE in Q6. change (2^37) with 137438953472 in Q6.
      generalize Q1 Q2 Q5 Q6 RSP; clear; intros. lia. }
  (* [comment removed for export] *)
  destruct PM as (id & sj' & MU & WM & MI' & IDR & HDR' & FC' & SH' & QC' & EKP & DKP & STATS' & LSJ' & UW' & FL' & IAS' & IAM' & DEP').
  fold lst in MU, QC', EKP, DKP, EBK. fold eb in MU, EBK. fold gl in MU. fold gq in MU, SH'.
  replace (UB - 16 + 16) with UB in MU, FC', SH' by (clear; lia).
  assert (ELST : lst = qlast L (q_loc Q)) by reflexivity. assert (EEB : eb = ek_b ek lst) by reflexivity.
  assert (EGL : gl = dk_glst g lst) by reflexivity. assert (EGQ : gq = shlen (rup n 8)) by reflexivity.
  clearbody lst eb gl gq.
  (* [comment removed for export] *)
  assert (EBNZ : 0x10007fff8000 <= eb) by (rewrite EEB; exact (ek_pre_b_hi _ _ _ _ _ _ _ _ EK)).   (* [comment removed for export] *)
  replace (eb + 8192) with (eb + qsz eb) in MU by (rewrite (qsz_pos eb) by (clear -EBNZ; lia); reflexivity).   (* [comment removed for export] *)
  assert (MUn : munch (WfS (bv_unsigned sp) (al_t L) UB gq (al_nodes L) (al_store L) lst eb gl) m m').
  { eapply munch_weaken; [| exact MU]. solve_sub_fp sp. }
  clear MU.
  assert (KF : kfactsS (bv_unsigned sp) (al_t L) mb ms UB gq (al_nodes L) (al_store L) (al_res L) (al_ctx L) lo lst eb gl).
  { unfold kfactsS. unfold K_HIGH_MEM in *.
    assert (GQ1 : 1 <= gq) by (clear -SHP EGQ; lia).
    generalize CEIL LO OT OC ON OS RES RHI RSP MLO ML1 ML3 MCE EUB UBS NB RUP SC_t SC_r SC_n SC_st SHE SHL SHLO SHHI GQ1 EGQ LSTF EBF GLF EBNZ. clear. intros.
    rewrite ?EGQ in SHL. unfold iclr, AIMG_LO, AIMG_HI in *.   (* [comment removed for export] *)
    (destruct LSTF as [Z0|(_ & FF)]; [rewrite (qsz_eq0 lst Z0) | rewrite (qsz_pos lst) by (atop_facts; lia)]);
    (destruct EBF as [Z1|FF1]; [exfalso; atop_facts; lia|]); rewrite (qsz_pos eb) by (atop_facts; lia); destruct GLF as [[_ Z2]|(_ & _ & [Z2|(_ & FF2)])];
    repeat match goal with H : _ /\ _ |- _ => destruct H end; repeat split; first [assumption | lia]. }
  pose proof (KS_img _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Kimg.
  pose proof (KS_low _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Klow.
  pose proof (KS_hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Khi.
  pose proof (KS_shad _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Kshad.
  pose proof (KS_ctx _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF (unbxF D_c_t) (unbxF D_c_res) (unbxF D_c_n) (unbxF D_c_s) SC_c) as Kctx.
  pose proof (KS_t _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF (unbxF D_t_res) (unbxF DL7) (unbxF DL8)) as Kt.
  pose proof (KS_res _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF (unbxF D_t_res) (unbxF D_n_res) (unbxF D_s_res)) as Kres.
  pose proof (KS_obj _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Kobj.
  pose proof (KS_chunk _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Kchunk.
  (* [comment removed for export] *)
  assert (SC : same_core st1 (st_after st2) /\ a_cinit (st_after st2) = a_cinit st /\ a_live (st_after st2) = delete p (a_live st) /\ a_next (st_after st2) = a_next st
               /\ a_space_beg (st_after st2) = a_space_beg st /\ a_ptr_array (st_after st2) = a_ptr_array st
               /\ (enq_is_app st = true -> a_cls (st_after st2) = a_cls st)
               /\ (enq_is_app st = false -> a_cls (st_after st2) = <[ K_BATCH_CLASS := cls_set_count (c_count (get_cls st K_BATCH_CLASS) - 1) (get_cls st K_BATCH_CLASS) ]> (a_cls st))).
  { pose proof (st_after_core st2) as [SC2 CL2'].
    assert (SC1 : same_core st1 st2 /\ (enq_is_app st = true -> a_cls st2 = a_cls st) /\ (enq_is_app st = false -> a_cls st2 = <[ K_BATCH_CLASS := cls_set_count (c_count (get_cls st K_BATCH_CLASS) - 1) (get_cls st K_BATCH_CLASS) ]> (a_cls st))).
    { subst st2. unfold st_enq. destruct (enq_app st1 ch) as [sx|] eqn:EAPP.
      - destruct (enq_app_Some st1 _ sx EAPP) as (l & bl & QL & NFz & ->). split; [repeat split; intros; reflexivity|].
        split; [intros _; reflexivity|]. intros EAx. exfalso.
        assert (EA1 : enq_is_app st1 = true) by (apply (proj2 (enq_is_app_spec st1 ch)); eexists; exact EAPP).
        change (enq_is_app st1) with (enq_is_app st) in EA1. congruence.
      - pose proof (enq_new_core ch st1) as (C1 & _ & _ & _ & _ & _ & C7). split; [exact C1|].
        split; [| intros _; exact C7]. intros EAx. exfalso.
        assert (EA1 : enq_is_app st1 = true) by exact EAx. destruct (proj1 (enq_is_app_spec st1 ch) EA1) as [s Hs]. congruence. }
    destruct SC1 as (SC1 & CLa & CLb). pose proof (same_core_trans _ _ _ SC1 SC2) as SC3.
    pose proof SC3 as SC0. destruct SC0 as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & _).
    split; [exact SC3|]. split; [exact F3|]. split; [exact F1|]. split; [exact F2|]. split; [exact F4|]. split; [exact F5|].
    split; [intros EAx; rewrite CL2'; exact (CLa EAx)| intros EAx; rewrite CL2'; exact (CLb EAx)]. }
  destruct SC as (SC & ECIN & ELIVE & ENEXT & ESB & EPA & CLa & CLb).
  pose proof SC as SC0. destruct SC0 as (_ & _ & _ & _ & _ & ENRES & ENSEC & GCo & M24a & M24b & M24c & M24d).
  set (st' := st_after st2) in *.
  set (X' := xfreeS X (enq_is_app st) k24).
  assert (GC24 : get_cls st' K_BATCH_CLASS = (if enq_is_app st then get_cls st K_BATCH_CLASS else cls_set_count (c_count (get_cls st K_BATCH_CLASS) - 1) (get_cls st K_BATCH_CLASS))).
  { unfold get_cls at 1. destruct (enq_is_app st) eqn:EAx; [rewrite (CLa eq_refl); reflexivity| rewrite (CLb eq_refl), lookup_insert_eq; reflexivity]. }
  assert (GCo' : forall c', c' <> K_BATCH_CLASS -> get_cls st' c' = get_cls st c') by (intros c' NE; rewrite (GCo c' NE); reflexivity).
  assert (NDS : forall c', ndist st' c' = ndist st c').
  { intros c'. unfold ndist. destruct (Z.eq_dec c' K_BATCH_CLASS) as [->|NE]; [rewrite M24b; reflexivity| rewrite (GCo' c' NE); reflexivity]. }
  assert (MC' : forall c', max_count st' c' = max_count st c') by (intros c'; unfold max_count; rewrite ECIN; reflexivity).
  (* [comment removed for export] *)
  assert (WFst1 : awf L st1 X) by (apply (awf_delete_sec L st X p mb ms n st1 WF LIVE); reflexivity).
  assert (WF' : awf L st' X').
  { subst X'. unfold xfreeS. destruct (enq_is_app st) eqn:EAx.
    - apply (awf_delete_sec L st X p mb ms n st' WF LIVE); [exact ESB| exact EPA| exact ECIN| exact (CLa eq_refl)| exact ELIVE| exact ENEXT].
    - destruct (NEWF eq_refl) as (NK & NBk & KK & NIB & JKb & FSH & CIN & POS).
      apply (awf_xbatch L st1 X k24 (c_count (get_cls st K_BATCH_CLASS)) WFst1 eq_refl POS NK).
      + exact ESB. + exact EPA. + exact ECIN. + rewrite ELIVE; reflexivity. + exact ENEXT.
      + intros c' NE. rewrite (GCo' c' NE). reflexivity.
      + rewrite GC24. reflexivity. }
  (* [comment removed for export] *)
  assert (RT' : arep_rt L m').
  { eapply arep_rt_frame; [exact MUn | exact WM | exact RT |]. unfold rt_hulls, ATP88, ATSD.
    repeat (apply Forall_cons; [cbn [fst snd]; first [apply Kimg; clear; unfold AIMG_HI, GOT_PGSZ, GOT_CFLAGS, ATP; lia | apply Kctx; clear; lia] |]). apply Forall_nil. }
  assert (INST' : ainstance L st' m').
  { eapply ainstance_frame; [exact MUn | exact WM | exact INST | exact ENRES | exact ENSEC | | |]; apply Kimg; clear; unfold AINSTANCE, AIMG_HI; lia. }
  assert (HRO' : arelro m') by (eapply arelro_frame; [exact MUn | exact HRO | apply Kimg; clear; unfold ARELRO_LO, ARELRO_HI, AIMG_HI; lia]).
  assert (HRT2' : arep_rt2 m') by (eapply arep_rt2_frame; [exact MUn | exact WM | exact HRT2 | | |]; apply Kimg; clear; unfold AIMG_HI, GOT_PGSZ, GOT_CFLAGS, ATP; lia).
  assert (RT3' : arep_rt3 m') by (eapply arep_rt3_frame; [exact MUn | exact WM | exact RT3 |]; unfold rt3_hulls; repeat (apply Forall_cons; [cbn [fst snd]; first [apply Kimg; clear; unfold AIMG_HI, GOT_PGSZ, GOT_CFLAGS, ATP; lia | apply Klow; clear; first [lia | apply Z.leb_le; vm_compute; reflexivity]]|]); apply Forall_nil).
  (* [comment removed for export] *)
  assert (THR' : athread L st' X' m').
  { unfold athread. split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]].
    - eapply cells_frame; [exact T0 | exact MUn | exact WM |]. cbn [cells_size csize Nat.add]. apply Kt; clear; lia.
    - eapply cells_frame; [exact T40 | exact MUn | exact WM |]. cbn [cells_size csize Nat.add]. apply Kt; clear; lia.
    - intros c' Hc'. destruct (Z.eq_dec c' K_BATCH_CLASS) as [->|NE].
      + destruct (CACHES K_BATCH_CLASS Hc') as [tail (CR & CHc & LCH)]. unfold acache_cells. cbv zeta.
        rewrite GC24, MC', ECIN. subst X'. rewrite xfreeS_cache, Z.eqb_refl, andb_true_r.
        replace (acache_addr L K_BATCH_CLASS) with (al_t L + 2128) in CR, CHc |- * by (unfold acache_addr, K_BATCH_CLASS; clear; lia).
        subst ek. unfold ek_of in EKP. destruct (enq_is_app st) eqn:EAx; cbn [ek_post negb] in EKP |- *.
        * destruct EKP as (_ & _ & _ & CR' & _). exists tail. split; [exact CR'|]. split; [| exact LCH].
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.u32arr_frame; [exact CHc | exact MUn | exact WM |]. rewrite length_app, length_map. apply Kt; clear -LCH; lia.
        * destruct EKP as (CR' & _). destruct (NEWF eq_refl) as (NK & NBk & KK & NIB & JKb & FSH & CIN & POS).
          cbn [c_count cls_set_count]. exists (Z_to_bv 64 (acompact K_BATCH_CLASS k24) :: tail).
          pose proof (cache24_split L st X k24 (c_count (get_cls st K_BATCH_CLASS)) WF eq_refl POS NK) as [CACHE LRL].
          split; [exact CR'|]. split.
          -- eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.u32arr_frame; [| exact MUn | exact WM |].
             ++ rewrite CACHE, map_app in CHc. cbn [map] in CHc. rewrite <- app_assoc in CHc. cbn [app] in CHc. exact CHc.
             ++ rewrite length_app, length_map. cbn [length].
                replace (length (removelast (xc_cache (x_cls X K_BATCH_CLASS))) + Datatypes.S (length tail))%nat with 16%nat
                  by (rewrite CACHE, length_app in LCH; cbn [length] in LCH; clear -LCH; lia).
                apply Kt; clear; lia.
          -- cbn [length]. rewrite CACHE, length_app in LCH. cbn [length] in LCH. clear -LCH. lia.
      + eapply acache_cells_frame; [exact MUn | exact WM | exact (CACHES c' Hc') | rewrite (GCo' c' NE); reflexivity | exact ECIN | |].
        * subst X'. rewrite xfreeS_cache. destruct (Z.eqb_spec c' K_BATCH_CLASS) as [E|_]; [exfalso; exact (NE E)|]. rewrite andb_false_r. reflexivity.
        * unfold acache_addr. unfold K_NUM_CLASSES, K_BATCH_CLASS in *. apply Kt; clear -Hc' NE; lia.
    - apply (junk_merge m' (al_t L + 2768) 16 16); [| | clear; lia | clear; lia].
      + eapply junk_frame; [exact (proj1 (junk_split m (al_t L + 2768) 16 16 CSTATS ltac:(clear; lia) ltac:(clear; lia))) | exact MUn | exact WM | intros _; apply Kt; clear; lia].
      + apply (junk_merge m' (al_t L + 2768 + 16) 8 8); [| | clear; lia | clear; lia].
        * replace (al_t L + 2768 + 16) with (al_t L + 2784) by (clear; lia).
          assert (STJ' : exists w : word, rw_cells asegs m' (al_t L + 2784) [C8 w]).
          { subst ek. unfold ek_of in EKP. destruct (enq_is_app st); cbn [ek_post] in EKP.
            - destruct EKP as (_ & _ & _ & _ & STS'). exists stj. exact STS'.
            - destruct EKP as (_ & STS' & _). exact STS'. }
          destruct STJ' as [w STS']. pose proof (junk_of_cells m' _ _ STS') as J. cbn in J. exact J.
        * replace (al_t L + 2768 + 16 + 8) with (al_t L + 2792) by (clear; lia).
          eapply junk_frame; [| exact MUn | exact WM | intros _; apply Kt; clear; lia].
          pose proof (junk_split m (al_t L + 2768) 16 16 CSTATS ltac:(clear; lia) ltac:(clear; lia)) as [_ CSb].
          pose proof (junk_split m (al_t L + 2768 + 16) 8 8 CSb ltac:(clear; lia) ltac:(clear; lia)) as [_ CSc].
          replace (al_t L + 2768 + 16 + 8) with (al_t L + 2792) in CSc by (clear; lia). exact CSc.
    - exists sj'. split; [exact STATS' | exact LSJ'].
    - exact UW'.
    - destruct TFS as (fs & TF1 & TF2). exists fs. split; [| exact TF2]. eapply cells_frame; [exact TF1 | exact MUn | exact WM |]. cbn [cells_size csize Nat.add]. apply Kt; clear; lia.
    - eapply wr_at_transport; [exact TSH | exact WM]. }
  (* [comment removed for export] *)
  assert (BDIS : forall q1 q2, In q1 (q_loc Q ++ q_glob Q) -> In q2 (q_loc Q ++ q_glob Q) ->
      abatch_addr L (qb_slot q1) = abatch_addr L (qb_slot q2) \/ abatch_addr L (qb_slot q1) + 8192 <= abatch_addr L (qb_slot q2) \/ abatch_addr L (qb_slot q2) + 8192 <= abatch_addr L (qb_slot q1)).
  { intros q1 q2 Hq1 Hq2. destruct (Z.eq_dec (qb_slot q1) (qb_slot q2)) as [E|NE]; [left; rewrite E; reflexivity| right].
    pose proof (slots_disjoint L K_BATCH_CLASS (qb_slot q1) (qb_slot q2) ltac:(pose proof (bslot_range L st X Q WF CP q1 Hq1); lia)
                  ltac:(pose proof (bslot_range L st X Q WF CP q2 Hq2); lia) NE ltac:(rewrite size_of_class_24; lia)) as D.
    rewrite size_of_class_24 in D. unfold abatch_addr. exact D. }
  assert (KDIS : forall q, In q (q_loc Q ++ q_glob Q) -> enq_is_app st = false ->
      abatch_addr L k24 + 8192 <= abatch_addr L (qb_slot q) \/ abatch_addr L (qb_slot q) + 8192 <= abatch_addr L k24).
  { intros q Hq EAx. destruct (NEWF EAx) as (NK & NBk & KK & NIB & _).
    assert (NE : k24 <> qb_slot q) by (intros ->; apply NIB; apply in_map; exact Hq).
    pose proof (slots_disjoint L K_BATCH_CLASS k24 (qb_slot q) ltac:(lia) ltac:(pose proof (bslot_range L st X Q WF CP q Hq); lia) NE ltac:(rewrite size_of_class_24; lia)) as D.
    rewrite size_of_class_24 in D. unfold abatch_addr. exact D. }
  (* [comment removed for export] *)
  assert (RC : forall c1 c2, c1 < c2 -> aregion L c1 + K_REGION <= aregion L c2) by (intros; apply regions_sep; assumption).
  assert (CLS' : forall c'', 1 <= c'' < K_NUM_CLASSES ->
      aregion_cells L st' m' c'' /\ afreearray L st' X' m' c'' /\ aslots L st' X' m' c'' /\ aslot_shadow L st' X' m' c'').
  { intros c'' Hc''. destruct (CLS c'' Hc'') as (REG & FARR & SLOTS & SHADOW).
    pose proof WF as WF0. destruct WF0 as (_ & _ & SAL & _ & _ & PERC & _).
    destruct (PERC c'' Hc'') as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & QLENF & QLENC & QCNTB & QND & QRANGE).
    pose proof (size_of_class_facts c'' Hc'') as [QS QS16].
    pose proof (aregion_mod L c'' SAL) as RM''.
    assert (EC1 : c_num_freed (get_cls st' c'') = c_num_freed (get_cls st c'')) by (destruct (Z.eq_dec c'' K_BATCH_CLASS) as [->|NE]; [exact M24c| rewrite (GCo' c'' NE); reflexivity]).
    assert (EC2 : c_mapped_free_array (get_cls st' c'') = c_mapped_free_array (get_cls st c'')) by (destruct (Z.eq_dec c'' K_BATCH_CLASS) as [->|NE]; [exact M24d| rewrite (GCo' c'' NE); reflexivity]).
    assert (EC3 : c_allocated_user (get_cls st' c'') = c_allocated_user (get_cls st c'')) by (destruct (Z.eq_dec c'' K_BATCH_CLASS) as [->|NE]; [exact M24b| rewrite (GCo' c'' NE); reflexivity]).
    assert (EC4 : c_mapped_user (get_cls st' c'') = c_mapped_user (get_cls st c'')) by (destruct (Z.eq_dec c'' K_BATCH_CLASS) as [->|NE]; [exact M24a| rewrite (GCo' c'' NE); reflexivity]).
    unfold K_NUM_CLASSES in Hc''.
    assert (RI : al_res L <= aregion L c'' /\ aregion L c'' + K_REGION <= al_space_beg L + K_SPACE_SIZE
                 /\ al_space_beg L + K_SPACE_SIZE + 4096 <= al_res L + 137439023104 /\ al_res L + 4096 <= aregion L c'').
    { unfold aregion, K_REGION, K_SPACE_SIZE. change (2^37) with 137438953472. clear -Hc'' RSP. lia. }
    destruct RI as (RI1 & RI2 & RI3 & RI4).
    split; [| split; [| split]].
    - eapply aregion_cells_frame; [exact MUn | exact WM | exact REG | exact EC1 | exact EC2 | exact EC3 | exact EC4 |].
      unfold aregion_info, ARI_STRIDE, K_SPACE_SIZE in *. change (2^37) with 137438953472 in *.
      apply Kres; try (clear -Hc'' RSP; lia).
      + destruct LSTF as [Z0|(_ & F1 & F2 & F3 & F4)]; [rewrite Z0; right; clear -RSP RES RHI Hc''; lia| right].
        clear -F2 A24 Hc''. unfold aregion, K_REGION, K_BATCH_CLASS, K_FREEARR_OFF in *. change (2^32) with 4294967296 in *. lia.
      + destruct EBF as [Z0|(F1 & F2 & F3 & F4)]; [rewrite Z0; right; clear -RSP RES RHI Hc''; lia| right].
        clear -F2 A24 Hc''. unfold aregion, K_REGION, K_BATCH_CLASS, K_FREEARR_OFF in *. change (2^32) with 4294967296 in *. lia.
      + assert (GLR : gl = 0 \/ gl + 8192 <= aregion L K_BATCH_CLASS + c_allocated_user (get_cls st K_BATCH_CLASS)).
        { destruct GLF as [[_ ->]|(_ & _ & [Z0|(_ & F1 & F2 & _)])]; [| left; exact Z0| right; exact F2].
          destruct LSTF as [Z0|(_ & F1 & F2 & _)]; [left; exact Z0| right; exact F2]. }
        destruct GLR as [Z0|F2]; [rewrite Z0; right; clear -RSP RES RHI Hc''; lia| right].
        clear -F2 A24 Hc''. unfold aregion, K_REGION, K_BATCH_CLASS, K_FREEARR_OFF in *. change (2^32) with 4294967296 in *. lia.
    - eapply afreearray_frame; [exact MUn | exact WM | exact FARR | exact EC1 | exact EC2 | | exact QLENF | exact Q5 | | clear -Q6; lia |].
      + subst X'. apply xfreeS_free.
      + assert (FA1 : aregion L c'' + K_FREEARR_OFF <= afreearr L c'' /\ afreearr L c'' + c_mapped_free_array (get_cls st c'') <= aregion L c'' + K_REGION).
        { unfold afreearr, K_FREEARR_OFF, K_FREEARR_MAX, K_REGION in *. clear -Q6. lia. }
        destruct FA1 as [FA1 FA2].
        apply Kres; [clear -RI1 FA1; unfold K_FREEARR_OFF in *; lia | clear -RI2 RI3 FA2; lia | clear -Q5 Q6; lia | | |].
        * destruct LSTF as [Z0|(_ & F1 & F2 & _)]; [rewrite Z0; right; clear -RI4 FA1 RES RHI; unfold K_FREEARR_OFF in *; lia|].
          exact (farr_vs_user L c'' K_BATCH_CLASS _ _ lst 8192 F1 ltac:(clear -F2 A24; lia) FA1 FA2).
        * destruct EBF as [Z0|(F1 & F2 & _)]; [rewrite Z0; right; clear -RI4 FA1 RES RHI; unfold K_FREEARR_OFF in *; lia|].
          exact (farr_vs_user L c'' K_BATCH_CLASS _ _ eb 8192 F1 ltac:(clear -F2 A24; lia) FA1 FA2).
        * assert (GLR : gl = 0 \/ (aregion L K_BATCH_CLASS <= gl /\ gl + 8192 <= aregion L K_BATCH_CLASS + c_allocated_user (get_cls st K_BATCH_CLASS))).
          { destruct GLF as [[_ ->]|(_ & _ & [Z0|(_ & F1 & F2 & _)])]; [| left; exact Z0| right; split; [exact F1| exact F2]].
            destruct LSTF as [Z0|(_ & F1 & F2 & _)]; [left; exact Z0| right; split; [exact F1| exact F2]]. }
          destruct GLR as [Z0|[F1 F2]]; [rewrite Z0; right; clear -RI4 FA1 RES RHI; unfold K_FREEARR_OFF in *; lia|].
          pose proof (farr_vs_user L c'' K_BATCH_CLASS _ _ gl 8192 F1 ltac:(clear -F2 A24; lia) FA1 FA2) as D. clear -D. lia.
      + assert (FA1 : aregion L c'' + K_FREEARR_OFF <= afreearr L c'' /\ afreearr L c'' + c_mapped_free_array (get_cls st c'') <= aregion L c'' + K_REGION).
        { unfold afreearr, K_FREEARR_OFF, K_FREEARR_MAX, K_REGION in *. clear -Q6. lia. }
        destruct FA1 as [FA1 FA2].
        apply Kshad.
        * rewrite shad_div. unfold ASHOFF, AIMG_HI, K_FREEARR_OFF in *. clear -RI1 FA1 RES RHI. Z.div_mod_to_equations. lia.
        * rewrite shad_div, shlen_div. unfold ASHOFF, K_SPACE_SIZE in *. clear -RI2 RI3 FA2 RES RHI. Z.div_mod_to_equations. lia.
        * apply shlen_nonneg. clear -Q5 Q6. lia.
        * assert (AM : afreearr L c'' mod 8 = 0) by (unfold afreearr, K_FREEARR_OFF; clear -RM''; Z.div_mod_to_equations; lia).
          rewrite SHE. destruct SC_r as [D|D].
          -- right. pose proof (shad_sep _ _ _ D MAL8) as HH. rewrite shlen_div in HH.
             pose proof (shad_mono (al_res L) (afreearr L c'') ltac:(clear -RI1 FA1; unfold K_FREEARR_OFF in *; lia)) as MM. clear -HH MM SHL. lia.
          -- left. apply (Z.le_trans _ (shad mb)); [apply shad_sep; [clear -D RI2 RI3 FA2; lia| exact AM] | clear; lia].
    - (* [comment removed for export] *)
      eapply (aslots_update_gen L _ m m' MUn WM st st' X X' c''); [exact SLOTS | apply NDS | exact EC3 | exact EC4 | |].
      + intros k'' Hk''.
        pose proof (slot_geo L st X c'' k'' ALO WF ltac:(unfold K_NUM_CLASSES; clear -Hc''; lia) Hk'') as (T16 & TM16 & TAL & P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & _).
        assert (D2 : (enq_is_app st = false /\ c'' = K_BATCH_CLASS /\ k'' = k24) \/ (enq_is_app st = true \/ c'' <> K_BATCH_CLASS \/ k'' <> k24))
          by (destruct (enq_is_app st); clear; lia).
        destruct D2 as [(EAx & E24 & EK24)|NE2].
        * (* [comment removed for export] *)
          subst c'' k''. right.
          subst X'. rewrite (busy_of_xfreeS X (enq_is_app st) k24 K_BATCH_CLASS k24), EAx. cbn [negb andb]. rewrite !Z.eqb_refl. cbn [andb].
          unfold aslot_busy, bbatch. cbn [xb_st xb_class xb_slot]. unfold xb_alloc. cbn [xb_class xb_slot]. rewrite size_of_class_24.
          subst ek. unfold ek_of in EKP. rewrite EAx in EKP. cbn [ek_post] in EKP. destruct EKP as (_ & _ & BC & BA & [bsb BJ] & _).
          fold (abatch_addr L k24) in BC, BA, BJ |- *. change (aslot_addr L K_BATCH_CLASS k24) with (abatch_addr L k24).
          replace 8192 with (24 + (8 * Z.of_nat (length [Z_to_bv 64 (UB - 16)]) + (8192 - 24 - 8 * 1))) by (cbn; lia).
          apply junk_merge; [| | clear; lia| cbn; clear; lia].
          -- pose proof (junk_of_cells m' _ _ BC) as J. cbn in J. exact J.
          -- apply junk_merge; [apply junk_of_u64arr; exact BA | | cbn; clear; lia | clear; lia].
             cbn [length Z.of_nat Pos.of_succ_nat]. eexists. exact BJ.
        * assert (T1 : negb (enq_is_app st) && (K_BATCH_CLASS =? c'') && (k24 =? k'') = false).
          { destruct (enq_is_app st); cbn [negb andb]; [reflexivity|].
            destruct (Z.eqb_spec K_BATCH_CLASS c'') as [E|]; [| reflexivity]. destruct (Z.eqb_spec k24 k'') as [E'|]; [| reflexivity]. exfalso.
            destruct NE2 as [NE|[NE|NE]]; [discriminate| apply NE; symmetry; exact E| apply NE; symmetry; exact E']. }
          assert (BX : busy_of X' c'' k'' = busy_of X c'' k'').
          { subst X'. rewrite (busy_of_xfreeS X (enq_is_app st) k24 c'' k''), T1. reflexivity. }
          (* [comment removed for export] *)
          assert (BQ : forall q, In q (q_loc Q ++ q_glob Q) -> c'' = K_BATCH_CLASS -> aslot_addr L c'' k'' = abatch_addr L (qb_slot q) ->
              exists yq, busy_of X c'' k'' = Some yq /\ xb_st yq = BBatch /\ xb_class yq = K_BATCH_CLASS /\ xb_slot yq = k''
                         /\ junk_at m (abatch_addr L (qb_slot q)) 8192 /\ k'' = qb_slot q).
          { intros q Hq -> EQA. destruct (bslot_busy L st X Q CP q Hq) as (yq & Hyq & Syq & Cyq & Kyq).
            assert (EK' : k'' = qb_slot q) by (unfold abatch_addr, aslot_addr in EQA; rewrite size_of_class_24 in EQA; clear -EQA; lia). subst k''.
            exists yq. pose proof (busy_of_In_nodup L st X yq WF Hyq) as BY. rewrite Cyq, Kyq in BY.
            split; [exact BY|]. split; [exact Syq|]. split; [exact Cyq|]. split; [exact Kyq|]. split; [| reflexivity].
            destruct SLOTS as [SLK _]. specialize (SLK (qb_slot q) Hk''). rewrite BY in SLK. unfold aslot_busy in SLK. rewrite Syq in SLK.
            unfold xb_alloc in SLK. rewrite Cyq, Kyq, size_of_class_24 in SLK. exact SLK. }
          assert (D3 : (c'' = K_BATCH_CLASS /\ lst <> 0 /\ aslot_addr L c'' k'' = lst) \/ (c'' <> K_BATCH_CLASS \/ lst = 0 \/ aslot_addr L c'' k'' <> lst)) by (clear; lia).
          destruct D3 as [(E24 & LNZ & EL)|NE3].
          -- (* [comment removed for export] *)
             right. rewrite BX. destruct LSTF as [Z0|((q & Hq & Eq) & F1 & F2 & F3 & F4)]; [exfalso; exact (LNZ Z0)|].
             destruct (BQ q ltac:(apply in_or_app; left; exact Hq) E24 ltac:(rewrite EL; exact Eq)) as (yq & BY & Syq & Cyq & Kyq & JQ & EKQ).
             rewrite BY. unfold aslot_busy. rewrite Syq. unfold xb_alloc. rewrite Cyq, Kyq, size_of_class_24, <- E24, EL.
             assert (QNE : a_qloc st <> []) by (intros QL0; apply LNZ; rewrite ELST; replace (q_loc Q) with (@nil qbatchc) by (destruct (q_loc Q); [reflexivity| rewrite QL0 in LN1; cbn in LN1; discriminate]); reflexivity).
             subst ek. unfold ek_of in EKP, EK. destruct (enq_is_app st) eqn:EAx; cbn [ek_post ek_pre] in EKP, EK.
             ** destruct EKP as (LB' & LA' & [bs LJ'] & _). destruct EK as (_ & _ & CNT' & _ & _ & _ & _ & LEN & _).
                rewrite ELST in LB', LA', LJ' |- *.
                set (cnt := b_count (List.last (a_qloc st) dummy_batch)) in *.
                replace 8192 with (24 + (8 * Z.of_nat (length (map (Z_to_bv 64) (qhdrs L (b_chunks (List.last (a_qloc st) dummy_batch)) (qb_ks (List.last (q_loc Q) dummy_qb))) ++ [Z_to_bv 64 (UB - 16)])) + (8192 - 24 - 8 * (cnt + 1))))
                  by (rewrite length_app, LEN; cbn [length]; clear -CNT'; lia).
                apply junk_merge; [| | clear; lia| rewrite length_app, LEN; cbn [length]; clear -CNT'; lia].
                +++ pose proof (junk_of_cells m' _ _ LB') as J. cbn in J. exact J.
                +++ apply junk_merge; [apply junk_of_u64arr; exact LA' | | rewrite length_app, LEN; cbn [length]; clear -CNT'; lia | clear -CNT'; lia].
                    rewrite length_app, LEN. cbn [length]. replace (8 * Z.of_nat (Z.to_nat cnt + 1)) with (8 * (cnt + 1)) by (clear -CNT'; lia). eexists. exact LJ'.
             ** destruct (a_qloc st) as [|b0 bs0] eqn:QL0; [exfalso; exact (QNE eq_refl)|]. rewrite <- QL0 in *.
                destruct EKP as (_ & _ & _ & _ & _ & [LB' LA']). destruct EK as ((_ & _ & _ & _ & _ & _ & _ & LEN0 & _) & _).
                rewrite ELST in LB', LA' |- *.
                replace 8192 with (24 + 8 * Z.of_nat (length (map (Z_to_bv 64) (qhdrs L (b_chunks (List.last (a_qloc st) dummy_batch)) (qb_ks (List.last (q_loc Q) dummy_qb))))))
                  by (rewrite LEN0; clear; lia).
                apply junk_merge; [| apply junk_of_u64arr; exact LA' | clear; lia| rewrite LEN0; clear; lia].
                pose proof (junk_of_cells m' _ _ LB') as J. cbn in J. exact J.
          -- assert (D4 : (g_drain g = true /\ c'' = K_BATCH_CLASS /\ gl <> 0 /\ aslot_addr L c'' k'' = gl /\ gl <> lst)
                        \/ (g_drain g = false \/ c'' <> K_BATCH_CLASS \/ gl = 0 \/ aslot_addr L c'' k'' <> gl \/ gl = lst)) by (destruct (g_drain g); clear; lia).
             destruct D4 as [(GD & E24 & GNZ & EG & GNL)|NE4].
             ** (* [comment removed for export] *)
                right. rewrite BX. destruct GLF as [[GD' _]|(_ & GQL & [Z0|((q & Hq & Eq) & F1 & F2 & F3 & F4)])]; [congruence| exfalso; exact (GNZ Z0)|].
                destruct (BQ q ltac:(apply in_or_app; right; exact Hq) E24 ltac:(rewrite EG; exact Eq)) as (yq & BY & Syq & Cyq & Kyq & JQ & EKQ).
                rewrite BY. unfold aslot_busy. rewrite Syq. unfold xb_alloc. rewrite Cyq, Kyq, size_of_class_24, <- E24, EG.
                assert (GNE : a_qglob st <> []) by (intros QG0; destruct (q_glob Q) eqn:QQ0; [destruct Hq| rewrite QG0 in LN2; cbn in LN2; discriminate]).
                unfold dk_post_mb in DKP. rewrite GD in DKP. destruct DKP as (_ & _ & GLN).
                assert (GF : g_full g = true) by (subst g; unfold g_of; cbn [g_full]; destruct (a_qglob st); [exfalso; exact (GNE eq_refl)| reflexivity]).
                rewrite GF, GL, <- GQL in GLN.
                replace 8192 with (8 + 8184) by (clear; lia). apply junk_merge; [| | clear; lia | clear; lia].
                +++ pose proof (junk_of_cells m' _ _ GLN) as J. cbn in J. exact J.
                +++ rewrite <- Eq in JQ. destruct (junk_split m gl 8 8184 JQ ltac:(clear; lia) ltac:(clear; lia)) as [_ J2].
                    eapply junk_frame; [exact J2 | exact MUn | exact WM |]. intros _.
                    assert (DL : lst = 0 \/ lst + 8192 <= gl \/ gl + 8192 <= lst).
                    { destruct LSTF as [Z0|((ql & Hql & Eql) & _)]; [left; exact Z0| right]. rewrite Eql, Eq.
                      destruct (BDIS ql q ltac:(apply in_or_app; left; exact Hql) ltac:(apply in_or_app; right; exact Hq)) as [E|E]; [| exact E].
                      exfalso. apply GNL. rewrite Eq, Eql. symmetry. exact E. }
                    assert (DE : eb = lst \/ eb + 8192 <= gl \/ gl + 8192 <= eb).
                    { destruct EBK as [E|[EAx E]]; [left; exact E| right]. rewrite E, Eq. exact (KDIS q ltac:(apply in_or_app; right; exact Hq) EAx). }
                    apply Kres; clear -F3 F4 RES RHI GNZ DL DE; lia.
             ** (* [comment removed for export] *)
                left. split; [exact BX|]. split.
                +++ assert (DQ : forall q, In q (q_loc Q ++ q_glob Q) -> (c'' <> K_BATCH_CLASS \/ aslot_addr L c'' k'' <> abatch_addr L (qb_slot q)) ->
                        aslot_addr L c'' k'' + size_of_class c'' <= abatch_addr L (qb_slot q) \/ abatch_addr L (qb_slot q) + 8192 <= aslot_addr L c'' k'').
                    { intros q Hq NE. pose proof (slots_sep_any L st X c'' k'' K_BATCH_CLASS (qb_slot q) ALO WF ltac:(unfold K_NUM_CLASSES; clear -Hc''; lia) (K24) Hk''
                                    (bslot_range L st X Q WF CP q Hq) ltac:(destruct NE as [NE|NE]; [left; exact NE| destruct (Z.eq_dec c'' K_BATCH_CLASS) as [->|NC']; [right| left; exact NC']];
                                                                                 intros EKK; apply NE; rewrite EKK; reflexivity)) as D.
                      rewrite size_of_class_24 in D. unfold abatch_addr. exact D. }
                    assert (DW13 : lst = 0 \/ aslot_addr L c'' k'' + size_of_class c'' <= lst \/ lst + 8192 <= aslot_addr L c'' k'').
                    { destruct LSTF as [Z0|((ql & Hql & Eql) & _)]; [left; exact Z0| right]. rewrite Eql. apply DQ; [apply in_or_app; left; exact Hql|].
                      destruct NE3 as [NE|[Z0|NE]]; [left; exact NE| exfalso| right; rewrite <- Eql; exact NE].
                      rewrite Eql in Z0. destruct (BGEO ql ltac:(apply in_or_app; left; exact Hql)) as (_ & _ & B3 & _). clear -Z0 B3 RES RHI. lia. }
                    assert (DW14 : eb = lst \/ aslot_addr L c'' k'' + size_of_class c'' <= eb \/ eb + 8192 <= aslot_addr L c'' k'').
                    { destruct EBK as [E|[EAx E]]; [left; exact E| right]. rewrite E. destruct (NEWF EAx) as (_ & _ & KK & _).
                      pose proof (slots_sep_any L st X c'' k'' K_BATCH_CLASS k24 ALO WF ltac:(unfold K_NUM_CLASSES; clear -Hc''; lia) (K24) Hk'' KK
                                    ltac:(destruct NE2 as [NE|[NE|NE]]; [rewrite EAx in NE; discriminate| left; exact NE| right; exact NE])) as D.
                      rewrite size_of_class_24 in D. unfold abatch_addr. exact D. }
                    assert (DW15 : gl = lst \/ gl = 0 \/ aslot_addr L c'' k'' + size_of_class c'' <= gl \/ gl + 8192 <= aslot_addr L c'' k'').
                    { destruct GLF as [[_ E]|(GD & GQL & [Z0|((q & Hq & Eq) & _)])]; [left; exact E| right; left; exact Z0| right; right].
                      rewrite Eq. apply DQ; [apply in_or_app; right; exact Hq|].
                      destruct NE4 as [NE|[NE|[NE|[NE|NE]]]]; [congruence| left; exact NE| | right; rewrite <- Eq; exact NE| ].
                      - exfalso. rewrite Eq in NE. destruct (BGEO q ltac:(apply in_or_app; right; exact Hq)) as (_ & _ & B3 & _). clear -NE B3 RES RHI. lia.
                      - rewrite NE in *. destruct NE3 as [NE'|[Z0|NE']]; [left; exact NE'| exfalso| right; rewrite <- Eq; exact NE'].
                        rewrite Eq in Z0. destruct (BGEO q ltac:(apply in_or_app; right; exact Hq)) as (_ & _ & B3 & _). clear -Z0 B3 RES RHI. lia. }
                    apply Kres; [clear -P5 RSP; lia | clear -P6 RSP; unfold K_SPACE_SIZE in *; lia | clear -T16; lia
                                | clear -DW13 P5 RSP RES RHI; lia | clear -DW14 DW13 P5 RSP RES RHI; lia | clear -DW15 DW13 P5 RSP RES RHI; lia].
                +++ intros b Hb. destruct (busy_of_Some_facts X c'' k'' b Hb) as (IB & CB' & KB'). split; [exact CB'|]. split; [exact KB'|]. exact (awf_fits L st X b WF IB).
      + intros POS''.
        set (AU := aregion L c'' + c_allocated_user (get_cls st c'')) in *.
        assert (U0 : aregion L c'' <= AU /\ AU + (c_mapped_user (get_cls st c'') - c_allocated_user (get_cls st c'')) <= aregion L c'' + K_FREEARR_OFF) by (subst AU; clear -Q1 Q2; lia).
        destruct U0 as [U0 U0'].
        assert (U2 : c'' = K_BATCH_CLASS -> aregion L K_BATCH_CLASS + c_allocated_user (get_cls st K_BATCH_CLASS) <= AU) by (intros E; subst AU; rewrite <- E; clear; lia).
        apply Kres; [clear -RI4 Q1 U0; lia | subst AU; clear -Q1 Q2 RI2 RI3; unfold K_FREEARR_OFF, K_REGION, K_SPACE_SIZE in *; lia | clear -POS''; lia | | |].
        * destruct LSTF as [Z0|(_ & F1 & F2 & _)]; [rewrite Z0; right; clear -RI4 RES RHI Q1 U0; lia|].
          exact (undist_vs_user L c'' K_BATCH_CLASS _ _ lst 8192 _ F1 F2 A24 U2 U0 U0').
        * destruct EBF as [Z0|(F1 & F2 & _)]; [rewrite Z0; right; clear -RI4 RES RHI Q1 U0; lia|].
          exact (undist_vs_user L c'' K_BATCH_CLASS _ _ eb 8192 _ F1 F2 A24 U2 U0 U0').
        * assert (GLR : gl = 0 \/ (aregion L K_BATCH_CLASS <= gl /\ gl + 8192 <= aregion L K_BATCH_CLASS + c_allocated_user (get_cls st K_BATCH_CLASS))).
          { destruct GLF as [[_ ->]|(_ & _ & [Z0|(_ & F1 & F2 & _)])]; [| left; exact Z0| right; split; [exact F1| exact F2]].
            destruct LSTF as [Z0|(_ & F1 & F2 & _)]; [left; exact Z0| right; split; [exact F1| exact F2]]. }
          destruct GLR as [Z0|[F1 F2]]; [rewrite Z0; right; clear -RI4 RES RHI Q1 U0; lia|].
          pose proof (undist_vs_user L c'' K_BATCH_CLASS _ _ gl 8192 _ F1 F2 A24 U2 U0 U0') as D. clear -D. lia.
    - (* [comment removed for export] *)
      eapply (aslot_shadow_update_gen L _ m m' MUn WM st st' X X' c''); [exact SHADOW | apply NDS | exact EC3 | exact EC4 | | | apply shlen_nonneg; clear -QS; lia].
      + intros k'' Hk''. left.
        pose proof (slot_geo L st X c'' k'' ALO WF ltac:(unfold K_NUM_CLASSES; clear -Hc''; lia) Hk'') as (T16 & TM16 & TAL & P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & _).
        split.
        -- subst X'. rewrite (busy_of_xfreeS X (enq_is_app st) k24 c'' k'').
           destruct (negb (enq_is_app st) && (K_BATCH_CLASS =? c'') && (k24 =? k'')) eqn:T1; [| reflexivity].
           destruct (enq_is_app st) eqn:EAx; [cbn in T1; discriminate|]. cbn [negb andb] in T1.
           destruct (Z.eqb_spec K_BATCH_CLASS c'') as [<-|]; [| discriminate]. destruct (Z.eqb_spec k24 k'') as [<-|]; [| discriminate].
           destruct (NEWF eq_refl) as (_ & NBk & _). rewrite NBk. rewrite size_of_class_24. rewrite slot_shadow_bbatch by (clear; change (shlen 8192) with 1024; lia).
           reflexivity.
        -- pose proof (slot_aligned L c'' k'' SAL ltac:(unfold K_NUM_CLASSES; clear -Hc''; lia)) as AL''.
           apply Kshad.
           ++ rewrite shad_div. unfold ASHOFF, AIMG_HI. clear -P7 RES RHI. Z.div_mod_to_equations. lia.
           ++ rewrite shad_div, shlen_div. unfold ASHOFF in *. clear -P8 T16. Z.div_mod_to_equations. lia.
           ++ apply shlen_nonneg. clear -T16; lia.
           ++ rewrite SHE. destruct SC_r as [D|D].
              ** right. pose proof (shad_sep _ _ _ D MAL8) as HH. rewrite shlen_div in HH.
                 pose proof (shad_mono (al_res L) (aslot_addr L c'' k'') ltac:(clear -P5 RSP; lia)) as MM. clear -HH MM SHL. lia.
              ** left. apply (Z.le_trans _ (shad mb)); [apply shad_sep; [clear -D P6 RI3; unfold K_SPACE_SIZE in *; lia| clear -AL''; Z.div_mod_to_equations; lia] | clear; lia].
      + intros POS''.
        set (AU := aregion L c'' + c_allocated_user (get_cls st c'')) in *.
        assert (U0 : aregion L c'' <= AU /\ AU + (c_mapped_user (get_cls st c'') - c_allocated_user (get_cls st c'')) <= aregion L c'' + K_FREEARR_OFF) by (subst AU; clear -Q1 Q2; lia).
        destruct U0 as [U0 U0'].
        assert (AM : AU mod 8 = 0) by (subst AU; pose proof (mod16_of_class _ _ Q3 QS16 ltac:(clear -QS; lia)) as AM; clear -AM RM''; Z.div_mod_to_equations; lia).
        apply Kshad.
        * rewrite shad_div. unfold ASHOFF, AIMG_HI. clear -U0 RI4 RES RHI. Z.div_mod_to_equations. lia.
        * rewrite shad_div, shlen_div. unfold ASHOFF, K_FREEARR_OFF, K_REGION, K_SPACE_SIZE in *. clear -U0' RI2 RI3 RES RHI. Z.div_mod_to_equations. lia.
        * clear -POS''; lia.
        * rewrite SHE. destruct SC_r as [D|D].
          -- right. pose proof (shad_sep _ _ _ D MAL8) as HH. rewrite shlen_div in HH.
             pose proof (shad_mono (al_res L) AU ltac:(clear -U0 RI4; lia)) as MM. clear -HH MM SHL. lia.
          -- left. apply (Z.le_trans _ (shad mb)); [apply shad_sep; [clear -D U0' RI2 RI3; unfold K_FREEARR_OFF, K_REGION, K_SPACE_SIZE in *; lia| exact AM] | clear; lia].
  }
  (* [comment removed for export] *)
  assert (AVL' : forall c'', 1 <= c'' < K_NUM_CLASSES -> ashadow_avail L st' m' c'').
  { intros c'' Hc''. pose proof WF as WF0. destruct WF0 as (_ & _ & SAL & _ & _ & PERC & _).
    destruct (PERC c'' Hc'') as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & _). pose proof (aregion_mod L c'' SAL) as RM''.
    assert (EC2 : c_mapped_free_array (get_cls st' c'') = c_mapped_free_array (get_cls st c'')) by (destruct (Z.eq_dec c'' K_BATCH_CLASS) as [->|NE]; [exact M24d| rewrite (GCo' c'' NE); reflexivity]).
    assert (EC4 : c_mapped_user (get_cls st' c'') = c_mapped_user (get_cls st c'')) by (destruct (Z.eq_dec c'' K_BATCH_CLASS) as [->|NE]; [exact M24a| rewrite (GCo' c'' NE); reflexivity]).
    unfold K_NUM_CLASSES in Hc''.
    assert (RI : al_res L + 4096 <= aregion L c'' /\ aregion L c'' + K_REGION <= al_space_beg L + K_SPACE_SIZE /\ al_space_beg L + K_SPACE_SIZE + 4096 <= al_res L + 137439023104).
    { unfold aregion, K_REGION, K_SPACE_SIZE. change (2^37) with 137438953472. clear -Hc'' RSP. lia. }
    destruct RI as (RI1 & RI2 & RI3).
    eapply ashadow_avail_frame; [exact MUn | exact WM | exact (AVL c'' ltac:(unfold K_NUM_CLASSES; exact Hc'')) | exact EC4 | exact EC2 | |].
    - intros POS''. set (AU := aregion L c'' + c_mapped_user (get_cls st c'')) in *.
      assert (U0 : aregion L c'' <= AU /\ AU + (K_FREEARR_OFF - c_mapped_user (get_cls st c'')) <= aregion L c'' + K_FREEARR_OFF) by (subst AU; clear -Q1 Q2; lia).
      destruct U0 as [U0 U0'].
      assert (AM : AU mod 8 = 0) by (subst AU; generalize Q4 RM''; clear; unfold K_USER_MAP; intros; Z.div_mod_to_equations; lia).
      apply Kshad.
      + rewrite shad_div. unfold ASHOFF, AIMG_HI. clear -U0 RI1 RES RHI. Z.div_mod_to_equations. lia.
      + rewrite shad_div, shlen_div. unfold ASHOFF, K_FREEARR_OFF, K_REGION, K_SPACE_SIZE in *. clear -U0' RI2 RI3 RES RHI. Z.div_mod_to_equations. lia.
      + clear -POS''; lia.
      + rewrite SHE. destruct SC_r as [D|D].
        * right. pose proof (shad_sep _ _ _ D MAL8) as HH. rewrite shlen_div in HH.
          pose proof (shad_mono (al_res L) AU ltac:(clear -U0 RI1; lia)) as MM. clear -HH MM SHL. lia.
        * left. apply (Z.le_trans _ (shad mb)); [apply shad_sep; [clear -D U0' RI2 RI3; unfold K_FREEARR_OFF, K_REGION, K_SPACE_SIZE in *; lia| exact AM] | clear; lia].
    - intros POS''. set (AU := afreearr L c'' + c_mapped_free_array (get_cls st c'')) in *.
      assert (FA : aregion L c'' + K_FREEARR_OFF <= AU /\ AU + (K_FREEARR_MAX - c_mapped_free_array (get_cls st c'')) <= aregion L c'' + K_REGION).
      { subst AU. unfold afreearr, K_FREEARR_OFF, K_FREEARR_MAX, K_REGION in *. clear -Q5 Q6. lia. }
      destruct FA as [FA1 FA2].
      assert (AM : AU mod 8 = 0) by (subst AU; generalize Q7 RM''; clear; unfold afreearr, K_FREEARR_OFF, K_FREEARR_MAP; intros; Z.div_mod_to_equations; lia).
      apply Kshad.
      + rewrite shad_div. unfold ASHOFF, AIMG_HI, K_FREEARR_OFF in *. clear -FA1 RI1 RES RHI. Z.div_mod_to_equations. lia.
      + rewrite shad_div, shlen_div. unfold ASHOFF, K_SPACE_SIZE in *. clear -FA2 RI2 RI3 RES RHI. Z.div_mod_to_equations. lia.
      + clear -POS''; lia.
      + rewrite SHE. destruct SC_r as [D|D].
        * right. pose proof (shad_sep _ _ _ D MAL8) as HH. rewrite shlen_div in HH.
          pose proof (shad_mono (al_res L) AU ltac:(clear -FA1 RI1; unfold K_FREEARR_OFF in *; lia)) as MM. clear -HH MM SHL. lia.
        * left. apply (Z.le_trans _ (shad mb)); [apply shad_sep; [clear -D FA2 RI2 RI3; unfold K_REGION, K_SPACE_SIZE in *; lia| exact AM] | clear; lia]. }
  (* [comment removed for export] *)
  assert (PD : Permutation (sec_chunks_of st') (sec_chunks_of st)).
  { apply (sec_chunks_of_free_sec st p mb ms n st' LIVE ELIVE). exact (st_after_enq_qfilt_sec st1 ch eq_refl). }
  assert (NOTL : ~ sec_live st' ch) by (apply (sec_not_live_after L st _ p mb ms n st' WFS (Permutation_refl _) LIVE ELIVE)).
  assert (LVE : forall j c, nth_error order j = Some c -> j <> i -> (sec_live st' c <-> sec_live st c)).
  { intros j c Hj NEj. apply (sec_live_other st p mb ms n st' c LIVE ELIVE).
    intros E. apply NEj. destruct WDo as [ND _].
    apply (proj1 (NoDup_nth_error order) ND j i); [apply (proj1 (nth_error_Some order j)); rewrite Hj; discriminate|]. rewrite Hj, NTH. unfold ch. rewrite E. reflexivity. }
  pose proof (ad_t_ptr L ALO) as D_t_p. pose proof (ad_ptr_res L ALO) as D_p_r. pose proof (ad_nodes_ptr L ALO) as D_n_p. pose proof (ad_store_ptr L ALO) as D_s_p.
  pose proof (ao_ptr L ALO) as OP. pose proof (aobj_int _ _ OP ltac:(clear; lia)) as (OPi & OPa & [kP OPs]). unfold adisj, aobj in D_t_p, D_p_r, D_n_p, D_s_p, OP.   (* [comment removed for export] *)
  assert (HS' : ASEC_of L st' X' m').
  { unfold ASEC_of, ASECc.
    pose proof HS as HS1. destruct HS1 as (_ & _ & _ & _ & SHZ0).
    split; [| split; [| split; [| split]]].
    - (* [comment removed for export] *) unfold asec_wf. rewrite EPA, WP, ENRES, ENSEC. change (a_nres st1) with (a_nres st). change (a_nsec st1) with (a_nsec st).
      split; [exact ALO|]. split; [reflexivity|]. split; [exact WR|]. split; [rewrite (Permutation_length PD); exact WL|]. split; [exact WB|].
      split; [rewrite Forall_forall in WF1 |- *; intros c Hc; apply WF1; eapply Permutation_in; [exact PD| exact Hc]|].
      eapply sec_disjoint_perm; [apply Permutation_sym; exact PD| exact WD].
    - (* [comment removed for export] *) exists order. rewrite ?ENRES, ?ENSEC. change (a_nres st1) with (a_nres st). change (a_nsec st1) with (a_nsec st).
      split; [eapply Permutation_trans; [exact PO| apply Permutation_sym; exact PD]|].
      unfold K_HIGH_MEM in *.
      split; [| split].
      + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.u64arr_frame; [exact U64| exact MUn| exact WM|]. rewrite length_map, LENO.
        apply Kobj; [clear -OP OPi OPs WB WR LENO; lia| clear -OP OPi OPs WB WR; lia| clear -WB; lia| clear -D_t_p WB WR; lia| clear -D_p_r WB WR; lia| clear -D_n_p WB WR; lia| clear -D_s_p WB WR; lia| clear -SC_p WB WR; lia].
      + eapply junk_frame; [exact JK| exact MUn| exact WM|]. intros POS.
        apply Kobj; [clear -OP OPi OPs WB WR POS; lia| clear -OP OPi OPs WB WR; lia| clear -WB POS; lia| clear -D_t_p WB WR; lia| clear -D_p_r WB WR; lia| clear -D_n_p WB WR; lia| clear -D_s_p WB WR; lia| clear -SC_p WB WR; lia].
      + intros j c Hj. destruct (Nat.eq_dec j i) as [->|NEji].
        * (* [comment removed for export] *)
          rewrite NTH in Hj. injection Hj as <-. exists false. split; [split; [discriminate| intros Hl; exfalso; exact (NOTL Hl)]|].
          unfold ch. cbn [asec_chunk]. pose proof CH as CH0. cbn [asec_chunk] in CH0.
          destruct CH0 as (G1 & G2 & G3 & G4 & _ & _ & _ & _ & _). unfold SEC_UOFF in *. rewrite <- ?EUB in *.
          replace (UB - 16 + 16) with UB in FC' by (clear; lia).
          split; [eapply cells_frame; [exact G1| exact MUn| exact WM| cbn; apply Kchunk; clear -EUB MSB; lia]|].
          split; [eapply junk_frame; [exact G2| exact MUn| exact WM| intros _; apply Kchunk; clear -EUB MSB; lia]|].
          split; [eapply cells_frame; [exact G3| exact MUn| exact WM| cbn; apply Kchunk; clear -EUB MSB; lia]|].
          split; [eapply junk_frame; [exact G4| exact MUn| exact WM| intros _; apply Kchunk; clear -EUB MSB; lia]|].
          split; [exists b1, ctx; split; [exact HDR'| split; [exact B1| split; [exact B13| exact CTX]]]|].
          split. { replace (ms - 6144) with (8 + (ms - 6144 - 8)) by (clear; lia). apply junk_merge; [| | clear; lia| clear -NMS N6 NB; lia].
                   - pose proof (junk_of_cells m' _ _ FC') as J. cbn in J. exact J.
                   - eapply junk_frame; [| exact MUn| exact WM| intros POS; apply Kchunk; clear -EUB MSB POS; lia].
                     replace (mb + 6128 + 24) with (UB + 8) in UJ by (rewrite EUB; clear; lia). exact UJ. }
          split; [eapply fill_frame; [exact S1| exact MUn| exact WM| intros _; apply Kshad; clear -SHLO SHHI SHE MSB; unfold AIMG_HI; Z.div_mod_to_equations; lia]|].
          rewrite (granules_rup n) by (clear -NB; lia). rewrite <- EGQ. unfold sec_user_shadow.
          split; [rewrite (granules_rup n) by (clear -NB; lia); rewrite <- EGQ; exact SH'|].
          replace (mb + 6128 + 16) with UB in S3 by (rewrite EUB; clear; lia).
          eapply fill_frame; [exact S3| exact MUn| exact WM| intros POS; apply Kshad; clear -SHLO SHHI SHE SHL SHP POS MSB; unfold AIMG_HI; Z.div_mod_to_equations; lia].
        * (* [comment removed for export] *)
          destruct (PER j c Hj) as (lvj & LVj & CHj). exists lvj. split; [rewrite (LVE j c Hj NEji); exact LVj|].
          assert (INj : In c order) by (eapply nth_error_In; exact Hj).
          pose proof (proj1 (Forall_forall _ _) WF1o c INj) as Wc. destruct c as [cc ck|mb' ms' n']; [destruct Wc|].
          destruct (sec_wf1_facts' L mb' ms' n' Wc) as (JAL & JLO & JCE & _ & _ & _ & JMSB & _ & _ & _ & (JC_t & _ & JC_r & _ & JC_n & JC_st & _) & _).
          assert (NEc : CSec mb' ms' n' <> ch).
          { intros E. apply NEji. destruct WDo as [ND _]. apply (proj1 (NoDup_nth_error order) ND j i); [apply (proj1 (nth_error_Some order j)); rewrite Hj; discriminate|]. rewrite Hj, NTH, E. reflexivity. }
          destruct WDo as [_ DJ]. assert (INo : In ch order) by (eapply nth_error_In; exact NTH).
          destruct (DJ _ _ INj INo NEc) as [Dc|Dc]; unfold ch in Dc; cbn [sec_mb sec_ms] in Dc.
          all: assert (JAL8 : mb' mod 8 = 0) by (clear -JAL; Z.div_mod_to_equations; lia).
          all: unfold K_HIGH_MEM in JLO, JCE.
          all: pose proof (ablk_lin _ _ JLO) as (JL1 & JL2 & JL3 & JL4); unfold AIMG_HI in JL1; pose proof (ablk_int _ _ JLO) as (kJ & KAJ & KBJ & KEJ & KCJ & KDJ).   (* [comment removed for export] *)
          all: eapply asec_chunk_frameD'; [exact MUn| exact Wc| | | | exists (Z.of_nat j); exact CHj].
          all: try (intros Ad kk Z1 Z2 Z3; apply Kobj; [clear -Z1 Z3 JLO JL1 KAJ KBJ KEJ KCJ KDJ; lia| clear -Z3 JCE; lia| clear -Z2; lia| clear -Z1 Z3 JC_t; lia| clear -Z1 Z3 JC_r; lia| clear -Z1 Z3 JC_n; lia| clear -Z1 Z3 JC_st; lia| clear -Z1 Z3 Dc; lia]).
          all: try (pose proof CHj as CH1; cbn [asec_chunk] in CH1; destruct CH1 as (Hh & _);
                    eapply cells_frame; [exact Hh| exact MUn| exact WM| cbn; apply Kobj; [clear -JLO JL1 JMSB KAJ KBJ KEJ KCJ KDJ; lia| clear -JCE JMSB; lia| clear; lia| clear -JC_t JMSB; lia| clear -JC_r JMSB; lia| clear -JC_n JMSB; lia| clear -JC_st JMSB; lia| clear -Dc JMSB; lia]]).
          -- intros Ad kk Z1 Z2 Z3. apply Kshad; [rewrite shad_div in Z1; unfold ASHOFF, AIMG_HI in *; clear -Z1 JLO JL1; Z.div_mod_to_equations; lia| rewrite shad_div in Z3; unfold ASHOFF in *; clear -Z3 JCE JAL8; Z.div_mod_to_equations; lia| clear -Z2; lia|].
             left. rewrite SHE. pose proof (shad_sep _ _ _ Dc JAL8) as HH. rewrite shlen_div in HH. clear -HH Z3. lia.
          -- intros Ad kk Z1 Z2 Z3. apply Kshad; [rewrite shad_div in Z1; unfold ASHOFF, AIMG_HI in *; clear -Z1 JLO JL1; Z.div_mod_to_equations; lia| rewrite shad_div in Z3; unfold ASHOFF in *; clear -Z3 JCE JAL8; Z.div_mod_to_equations; lia| clear -Z2; lia|].
             right. rewrite SHE. pose proof (shad_sep _ _ _ Dc MAL8) as HH. rewrite shlen_div in HH. clear -HH Z1 SHL. lia.
    - (* [comment removed for export] *) destruct SINST as (I1 & [srt I2] & I3 & I4 & I5 & I6). unfold asec_inst. unfold AINSTANCE in *.
      split; [eapply cells_frame; [exact I1| exact MUn| exact WM| cbn; apply Kimg; clear; unfold AIMG_HI, GOT_PGSZ, GOT_CFLAGS, ATP; lia]|].
      split; [exists srt; eapply cells_frame; [exact I2| exact MUn| exact WM| cbn; apply Kimg; clear; unfold AIMG_HI, GOT_PGSZ, GOT_CFLAGS, ATP; lia]|].
      split; [eapply junk_frame; [exact I3| exact MUn| exact WM| intros _; apply Kimg; clear; unfold AIMG_HI, GOT_PGSZ, GOT_CFLAGS, ATP; lia]|].
      split; [eapply junk_frame; [exact I4| exact MUn| exact WM| intros _; apply Kimg; clear; unfold AIMG_HI, GOT_PGSZ, GOT_CFLAGS, ATP; lia]|].
      split; [eapply cells_frame; [exact I5| exact MUn| exact WM| cbn; apply Kimg; clear; unfold AIMG_HI, GOT_PGSZ, GOT_CFLAGS, ATP; lia]|].
      eapply junk_frame; [exact I6| exact MUn| exact WM| intros _; apply Kimg; clear; unfold AIMG_HI, GOT_PGSZ, GOT_CFLAGS, ATP; lia].
    - (* [comment removed for export] *) unfold aprim0 in *. eapply azero_frame; [exact PZ| exact MUn| exact WM|]. intros POS.
      apply Kshad.
      + rewrite shad_div. unfold ASHOFF, AIMG_HI. clear -RSP RES RHI. Z.div_mod_to_equations. lia.
      + rewrite shad_div, shlen_div. unfold ASHOFF. clear -SP2. unfold K_REGION, K_SPACE_SIZE, K_SPACE_EXTRA in *. change (2^37) with 137438953472 in *. change (2^32) with 4294967296 in *. Z.div_mod_to_equations. lia.
      + clear -POS; lia.
      + rewrite SHE. destruct SC_r as [D|D].
        * right. pose proof (shad_sep _ _ _ D MAL8) as HH. rewrite shlen_div in HH.
          pose proof (shad_mono (al_res L) (al_space_beg L) ltac:(clear -RSP; lia)) as MM. clear -HH MM SHL. lia.
        * left. apply (Z.le_trans _ (shad mb)); [apply shad_sep; [clear -D SP2 RSP; unfold K_REGION, K_SPACE_SIZE, K_SPACE_EXTRA in *; lia| clear -SP3; unfold K_ALIGN in SP3; Z.div_mod_to_equations; lia] | clear; lia].
    - (* [comment removed for export] *) intros x Hx HFh HC.
      assert (HC0 : Forall (fun c => ~ (sec_mb c <= x < sec_mb c + sec_ms c)) (sec_chunks_of st)).
      { rewrite Forall_forall in HC |- *. intros c Hin. apply HC. eapply Permutation_in; [apply Permutation_sym; exact PD| exact Hin]. }
      assert (INst : In ch (sec_chunks_of st)) by (eapply Permutation_in; [exact PO| eapply nth_error_In; exact NTH]).
      pose proof (proj1 (Forall_forall _ _) HC0 ch INst) as NX. unfold ch in NX. cbn [sec_mb sec_ms] in NX.
      unfold K_HIGH_MEM, AIMG_HI, KLS in Hx.   (* [comment removed for export] *)
      assert (SX : 0 <= shad x < 2^64) by (rewrite shad_div; unfold ASHOFF, K_HIGH_MEM in *; unfold AIMG_HI, KLS in Hx; clear -Hx; Z.div_mod_to_equations; lia).   (* [comment removed for export] *)
      rewrite <- (SHZ0 x ltac:(unfold K_HIGH_MEM; exact Hx) HFh HC0). apply MUn. rewrite wa_unsigned by exact SX.
      eapply (disjoint_outside _ (shad x) 1); [| clear; lia]. apply Kshad; [rewrite shad_div; unfold ASHOFF, AIMG_HI; clear -Hx; Z.div_mod_to_equations; lia| rewrite shad_div; unfold ASHOFF; pose proof atop_range as AR8; clear -Hx AR8; Z.div_mod_to_equations; lia| clear; lia|].   (* [comment removed for export] *)
      rewrite SHE. destruct (Z_lt_le_dec x mb) as [LT|GE].
      + left. rewrite !shad_div. clear -LT MAL8. Z.div_mod_to_equations. lia.
      + right. rewrite !shad_div in *. clear -GE NX SHL MAL8 MSAL. Z.div_mod_to_equations. lia. }
  assert (BL' : ablocks L st' X' (lb_remove p LB)).
  { eapply (ablocks_free_sec L st X LB p mb ms n st' X' LIVE WF ELIVE); [| exact BL]. intros y Hy. subst X'. apply In_xfreeS. exact Hy. }
  assert (FKD : forall cls FA sz, In (mkABlock (ABFake cls) FA sz) LB -> al_fake L <= FA /\ 0 <= sz /\ FA + sz <= al_fake L + 11571200)
    by (intros cls FA sz Hin; exact (proj1 (proj2 BL) cls FA sz Hin)).
  pose proof (ao_fake L ALO) as FKO. pose proof (aobj_int _ _ FKO ltac:(clear; lia)) as (FKi & FKa & [kF FBND]). unfold aobj in FKO.   (* [comment removed for export] *)
  pose proof (ad_t_fake L ALO) as D_t_f. pose proof (ad_fake_res L ALO) as D_f_res. pose proof (ad_nodes_fake L ALO) as D_n_f. pose proof (ad_store_fake L ALO) as D_s_f.
  unfold adisj in D_t_f, D_f_res, D_n_f, D_s_f. box D_t_f. box D_f_res. box D_n_f. box D_s_f.
  assert (SHB : (addr! (shad AddrAU.img_hi)) <= shad UB /\ shad UB + gq <= 17594333495296) by (clear -SHLO SHHI SHE SHL; lia).   (* [comment removed for export] *)
  assert (HFK' : AFK L (lb_remove p LB) m').
  { eapply (hf_blocks _ HL L LB); [eapply (hf_frame _ HL L LB m m'); [exact HFK | exact MUn | exact WM |] |].
    - pose proof (ao_dtls L ALO) as DTO. pose proof (aobj4_int _ DTO) as (_ & _ & [kD DBND] & [jD DIMG]). unfold aobj in DTO.   (* [comment removed for export] *)
      pose proof (ad_t_dtls L ALO) as D1. pose proof (ad_dtls_res L ALO) as D2. pose proof (ad_nodes_dtls L ALO) as D3. pose proof (ad_store_dtls L ALO) as D4.
      unfold adisj in D1, D2, D3, D4.
      unfold fake_untouched. unfold K_SPACE_SIZE, K_HIGH_MEM in *. change (2^37) with 137438953472 in *.
      assert (SHF : (shad (al_fake L) + shlen 11571200 <= shad UB \/ shad UB + gq <= shad (al_fake L))
                    /\ (addr! (shad AddrAU.img_hi)) <= shad (al_fake L) /\ shad (al_fake L) + shlen 11571200 <= 17594333495296).   (* [comment removed for export] *)
      { split; [| rewrite shad_div, shlen_div; unfold ASHOFF; pose proof atop_range as AR8; clear -FKO FKi FBND AR8; Z.div_mod_to_equations; lia].
        rewrite SHE. destruct SC_f as [D|D].
        - right. pose proof (shad_sep _ _ _ D MAL8) as HH. rewrite shlen_div in HH. clear -HH SHL. lia.
        - left. apply (Z.le_trans _ (shad mb)); [apply shad_sep; [exact D| clear -FKO FKi FBND; Z.div_mod_to_equations; lia] | clear; lia]. }
      destruct SHF as (SHF1 & SHF2 & SHF3).
      pose proof D_t_f as DTF; unbox DTF. pose proof D_f_res as DFR; unbox DFR. pose proof D_n_f as DNF; unbox DNF. pose proof D_s_f as DSF; unbox DSF.
      assert (LSTR : (lst = 0 /\ qsz lst = 8) \/ (al_res L + 4096 <= lst /\ lst + 8192 <= al_res L + 137439023104 /\ qsz lst = 8192))   (* [comment removed for export] *)
        by (destruct LSTF as [Z0|(_ & _ & _ & F3 & F4)]; [left; split; [exact Z0| apply qsz_eq0; exact Z0]| right; split; [exact F3| split; [exact F4| apply qsz_pos; clear -F3 RES RHI; lia]]]).
      assert (EBR : al_res L + 4096 <= eb /\ eb + 8192 <= al_res L + 137439023104 /\ qsz eb = 8192) by (destruct EBF as [Z0|(_ & _ & F3 & F4)]; [exfalso; clear -Z0 EBNZ; lia| split; [assumption| split; [assumption| apply qsz_pos; clear -EBNZ; lia]]]).   (* [comment removed for export] *)
      assert (GLRR : gl = lst \/ gl = 0 \/ (al_res L + 4096 <= gl /\ gl + 8192 <= al_res L + 137439023104))
        by (destruct GLF as [[_ Z2]|(_ & _ & [Z2|(_ & _ & _ & H3 & H4)])]; [left; exact Z2| right; left; exact Z2| right; right; split; assumption]).
      (*             (    , proof only): the 11-15 `do 16` sweep as 8 sentences of `do 2`, the same tactic body (one goal is left after each iteration) *)
      do 2 (apply Forall_cons; [cbn [fst snd]; unfold AIMG_HI in *;
        first [ solve [clear -CEIL LO OT TBND TIMG RES RHI FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -OT TBND TIMG FKO FKi FBND DTO DBND DIMG DTF D1 SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -ON NBND Ni OS SBND Si FKO FKi FBND DTO DBND DIMG DNF DSF D3 D4 SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -SHB SHF1 SHF2 SHF3 FKO FKi FBND DTO DBND DIMG; repeat (split; [lia|]); lia]
              | solve [clear -SC_f SC_d EUB UBS NB RUP MLO ML1 ML3 KAM KBM KEM KCM KDM MCE FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR; repeat (split; [lia|]); lia]
              | solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 EBR; repeat (split; [lia|]); lia]
              | solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR GLRR; repeat (split; [lia|]); lia]
              | match goal with |- ?G => idtac "FAKELEFT" G end ] |]).
      do 2 (apply Forall_cons; [cbn [fst snd]; unfold AIMG_HI in *;
        first [ solve [clear -CEIL LO OT TBND TIMG RES RHI FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -OT TBND TIMG FKO FKi FBND DTO DBND DIMG DTF D1 SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -ON NBND Ni OS SBND Si FKO FKi FBND DTO DBND DIMG DNF DSF D3 D4 SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -SHB SHF1 SHF2 SHF3 FKO FKi FBND DTO DBND DIMG; repeat (split; [lia|]); lia]
              | solve [clear -SC_f SC_d EUB UBS NB RUP MLO ML1 ML3 KAM KBM KEM KCM KDM MCE FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR; repeat (split; [lia|]); lia]
              | solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 EBR; repeat (split; [lia|]); lia]
              | solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR GLRR; repeat (split; [lia|]); lia]
              | match goal with |- ?G => idtac "FAKELEFT" G end ] |]).
      do 2 (apply Forall_cons; [cbn [fst snd]; unfold AIMG_HI in *;
        first [ solve [clear -CEIL LO OT TBND TIMG RES RHI FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -OT TBND TIMG FKO FKi FBND DTO DBND DIMG DTF D1 SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -ON NBND Ni OS SBND Si FKO FKi FBND DTO DBND DIMG DNF DSF D3 D4 SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -SHB SHF1 SHF2 SHF3 FKO FKi FBND DTO DBND DIMG; repeat (split; [lia|]); lia]
              | solve [clear -SC_f SC_d EUB UBS NB RUP MLO ML1 ML3 KAM KBM KEM KCM KDM MCE FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR; repeat (split; [lia|]); lia]
              | solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 EBR; repeat (split; [lia|]); lia]
              | solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR GLRR; repeat (split; [lia|]); lia]
              | match goal with |- ?G => idtac "FAKELEFT" G end ] |]).
      do 2 (apply Forall_cons; [cbn [fst snd]; unfold AIMG_HI in *;
        first [ solve [clear -CEIL LO OT TBND TIMG RES RHI FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -OT TBND TIMG FKO FKi FBND DTO DBND DIMG DTF D1 SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -ON NBND Ni OS SBND Si FKO FKi FBND DTO DBND DIMG DNF DSF D3 D4 SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -SHB SHF1 SHF2 SHF3 FKO FKi FBND DTO DBND DIMG; repeat (split; [lia|]); lia]
              | solve [clear -SC_f SC_d EUB UBS NB RUP MLO ML1 ML3 KAM KBM KEM KCM KDM MCE FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR; repeat (split; [lia|]); lia]
              | solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 EBR; repeat (split; [lia|]); lia]
              | solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR GLRR; repeat (split; [lia|]); lia]
              | match goal with |- ?G => idtac "FAKELEFT" G end ] |]).
      do 2 (apply Forall_cons; [cbn [fst snd]; unfold AIMG_HI in *;
        first [ solve [clear -CEIL LO OT TBND TIMG RES RHI FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -OT TBND TIMG FKO FKi FBND DTO DBND DIMG DTF D1 SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -ON NBND Ni OS SBND Si FKO FKi FBND DTO DBND DIMG DNF DSF D3 D4 SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -SHB SHF1 SHF2 SHF3 FKO FKi FBND DTO DBND DIMG; repeat (split; [lia|]); lia]
              | solve [clear -SC_f SC_d EUB UBS NB RUP MLO ML1 ML3 KAM KBM KEM KCM KDM MCE FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR; repeat (split; [lia|]); lia]
              | solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 EBR; repeat (split; [lia|]); lia]
              | solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR GLRR; repeat (split; [lia|]); lia]
              | match goal with |- ?G => idtac "FAKELEFT" G end ] |]).
      do 2 (apply Forall_cons; [cbn [fst snd]; unfold AIMG_HI in *;
        first [ solve [clear -CEIL LO OT TBND TIMG RES RHI FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -OT TBND TIMG FKO FKi FBND DTO DBND DIMG DTF D1 SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -ON NBND Ni OS SBND Si FKO FKi FBND DTO DBND DIMG DNF DSF D3 D4 SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -SHB SHF1 SHF2 SHF3 FKO FKi FBND DTO DBND DIMG; repeat (split; [lia|]); lia]
              | solve [clear -SC_f SC_d EUB UBS NB RUP MLO ML1 ML3 KAM KBM KEM KCM KDM MCE FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR; repeat (split; [lia|]); lia]
              | solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 EBR; repeat (split; [lia|]); lia]
              | solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR GLRR; repeat (split; [lia|]); lia]
              | match goal with |- ?G => idtac "FAKELEFT" G end ] |]).
      do 2 (apply Forall_cons; [cbn [fst snd]; unfold AIMG_HI in *;
        first [ solve [clear -CEIL LO OT TBND TIMG RES RHI FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -OT TBND TIMG FKO FKi FBND DTO DBND DIMG DTF D1 SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -ON NBND Ni OS SBND Si FKO FKi FBND DTO DBND DIMG DNF DSF D3 D4 SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -SHB SHF1 SHF2 SHF3 FKO FKi FBND DTO DBND DIMG; repeat (split; [lia|]); lia]
              | solve [clear -SC_f SC_d EUB UBS NB RUP MLO ML1 ML3 KAM KBM KEM KCM KDM MCE FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR; repeat (split; [lia|]); lia]
              | solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 EBR; repeat (split; [lia|]); lia]
              | solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR GLRR; repeat (split; [lia|]); lia]
              | match goal with |- ?G => idtac "FAKELEFT" G end ] |]).
      do 2 (apply Forall_cons; [cbn [fst snd]; unfold AIMG_HI in *;
        first [ solve [clear -CEIL LO OT TBND TIMG RES RHI FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -OT TBND TIMG FKO FKi FBND DTO DBND DIMG DTF D1 SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -ON NBND Ni OS SBND Si FKO FKi FBND DTO DBND DIMG DNF DSF D3 D4 SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -SHB SHF1 SHF2 SHF3 FKO FKi FBND DTO DBND DIMG; repeat (split; [lia|]); lia]
              | solve [clear -SC_f SC_d EUB UBS NB RUP MLO ML1 ML3 KAM KBM KEM KCM KDM MCE FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR; repeat (split; [lia|]); lia]
              | solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 EBR; repeat (split; [lia|]); lia]
              | solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR GLRR; repeat (split; [lia|]); lia]
              | match goal with |- ?G => idtac "FAKELEFT" G end ] |]).
      apply Forall_nil.
    - intros cls FA sz. rewrite (In_lb_remove p LB). cbn. split; [intros [Hin _]; exact Hin| intros Hin; split; [exact Hin| discriminate]]. }
  assert (QH : qhdr L ch 0 = UB - 16) by (unfold ch; cbn [qhdr]; unfold PG; rewrite RZ, EUB; clear; lia).
  (* [comment removed for export] *)
  assert (GNB : g_nb g = Z.of_nat (length (a_qglob st))) by reflexivity.
  assert (GFST : g_fst g = qfirst L (q_glob Q)) by reflexivity.
  assert (GQB : g_qb g = a_qglob_bytes st) by reflexivity.
  assert (GFU : g_full g = match a_qglob st with [] => false | _ :: _ => true end) by reflexivity.
  destruct DKP as [MX' DKP'].
  pose proof NUMB as NUM'.
  pose proof (st_after_q st2) as [DRN NDR]. fold st' in DRN, NDR.
  assert (QK' : aquar_glob_const_mb qmb m').
  { split; [| exact MX']. eapply cells_frame; [exact QK | exact MUn | exact WM |]. cbn [cells_size csize Nat.add]. apply Kimg; clear; unfold AQ_MAX, AIMG_HI; lia. }
  assert (IA' : aintal true m').
  { split; [exact FL'|]. split; [exact IAS'|]. intros _ j Hj. apply IAM'. revert Hj. clear. unfold AIA_MAP1_LEN. intros Hj. Z.div_mod_to_equations. lia. }
  (* [comment removed for export] *)
  assert (BLST : forall q, In q (q_loc Q ++ q_glob Q) -> abatch_addr L (qb_slot q) <> lst ->
      abatch_addr L (qb_slot q) + 8192 <= lst \/ lst + 8192 <= abatch_addr L (qb_slot q) \/ lst = 0).
  { intros q Hq NE. destruct LSTF as [Z0|((ql & Hql & Eql) & _)]; [right; right; exact Z0|].
    destruct (BDIS q ql Hq ltac:(apply in_or_app; left; exact Hql)) as [E|E]; [exfalso; apply NE; rewrite Eql; exact E| rewrite Eql].
    destruct E as [E|E]; [left; exact E| right; left; exact E]. }
  assert (BFR : forall q, In q (q_loc Q ++ q_glob Q) -> abatch_addr L (qb_slot q) <> lst -> abatch_addr L (qb_slot q) <> gl ->
      disjoint_from (WfS (bv_unsigned sp) (al_t L) UB gq (al_nodes L) (al_store L) lst eb gl) (abatch_addr L (qb_slot q)) 8192).
  { intros q Hq NL NG. destruct (BGEO q Hq) as (_ & _ & F3 & F4). pose proof (BLST q Hq NL) as DL.
    assert (DE : eb = lst \/ abatch_addr L (qb_slot q) + 8192 <= eb \/ eb + 8192 <= abatch_addr L (qb_slot q)).
    { destruct EBK as [E|[EA E]]; [left; exact E| right]. rewrite E.
      destruct (KDIS q Hq EA) as [D|D]; [right; exact D| left; exact D]. }
    assert (DG : gl = lst \/ gl = 0 \/ abatch_addr L (qb_slot q) + 8192 <= gl \/ gl + 8192 <= abatch_addr L (qb_slot q)).
    { destruct GLF as [[_ E]|(_ & _ & [Z0|((qg & Hqg & Eqg) & _)])]; [left; exact E| right; left; exact Z0| right; right].
      destruct (BDIS q qg Hq ltac:(apply in_or_app; right; exact Hqg)) as [E|E]; [exfalso; apply NG; rewrite Eqg; exact E| rewrite Eqg; exact E]. }
    apply Kres; clear -F3 F4 RES RHI DL DE DG; lia. }
  assert (HQ' : exists Q', AQUAR_mb qmb B L st' X' Q' m').
  { subst ek. unfold ek_of in EKP, EK, QC', DKP', EEB, SB1, GDR, GL, GLST.
    destruct (enq_is_app st) eqn:EA; cbn [ek_nb ek_fst ek_lst ek_delta ek_b ek_post ek_pre] in EKP, EK, QC', DKP', EEB, SB1, GDR, GL, GLST.
    - (* [comment removed for export] *)
      destruct EKP as (LB' & LA' & [bs LJ'] & _). destruct EK as (_ & _ & CNT' & _ & _ & _ & _ & LEN & _).
      (* [comment removed for export] *)
      pose proof EA as EA0. unfold enq_is_app in EA0. destruct (rev (a_qloc st)) as [|blr rl] eqn:RV; [discriminate|].
      assert (QL : a_qloc st = rev rl ++ [blr]) by (rewrite <- (rev_involutive (a_qloc st)), RV; reflexivity).
      destruct (Z.eqb_spec (b_count blr) Q_BATCH) as [|NFULL]; [discriminate|]. clear EA0.
      set (l := rev rl) in *. set (bl := blr) in *.
      assert (LQ : (0 < length (q_loc Q))%nat) by (rewrite LN1, QL, length_app; cbn; clear; lia).
      assert (QQ : q_loc Q = removelast (q_loc Q) ++ [List.last (q_loc Q) dummy_qb]) by (apply app_removelast_last; destruct (q_loc Q); [cbn in LQ; clear -LQ; lia| discriminate]).
      set (ql := removelast (q_loc Q)) in *. set (qz := List.last (q_loc Q) dummy_qb) in *.
      assert (LNl : length ql = length l) by (rewrite QQ, QL, !length_app in LN1; cbn in LN1; clear -LN1; lia).
      assert (LST : List.last (a_qloc st) dummy_batch = bl) by (rewrite QL; apply last_app1). rewrite LST in *.
      assert (QLST : lst = abatch_addr L (qb_slot qz)) by (rewrite ELST, QQ; apply qlast_app1).
      set (bl' := mkABatch (b_count bl + 1) (b_size bl + n) (ch :: b_chunks bl)) in *.
      set (qz' := mkQB (qb_slot qz) (0 :: qb_ks qz)) in *.
      assert (EAPP : enq_app st1 ch = Some (set_qloc (l ++ [bl']) (a_qloc_bytes st1 + n) st1)).
      { unfold enq_app. change (a_qloc st1) with (a_qloc st). rewrite RV. fold bl. replace (b_count bl =? Q_BATCH) with false by (symmetry; apply Z.eqb_neq; exact NFULL).
        subst bl'. reflexivity. }
      assert (Q2 : a_qloc st2 = l ++ [bl'] /\ a_qloc_bytes st2 = a_qloc_bytes st + n /\ a_qglob st2 = a_qglob st /\ a_qglob_bytes st2 = a_qglob_bytes st).
      { subst st2. unfold st_enq. rewrite EAPP. subst st1. cbn. repeat split; reflexivity. }
      destruct Q2 as (QL2 & QB2 & QG2 & QGB2).
      (* [comment removed for export] *)
      unfold abatches in ABL, ABG. rewrite QL, QQ in ABL. apply abatches_to_app in ABL; [| exact LNl]. destruct ABL as [ABl ABz].
      cbn [abatches_to qaddrs map hd] in ABz. destruct ABz as [(Z1 & Z2 & Z3 & Z4 & Z5 & Z6) _].
      assert (ABl' : abatches_to L m' l ql (hd 0 (qaddrs L [qz']))).
      { cbn [qaddrs map hd qz' qb_slot]. cbn [qaddrs map hd] in ABl. eapply abatches_to_frame; [exact MUn | exact WM | exact ABl |].
        intros q Hq. assert (INq : In q (q_loc Q ++ q_glob Q)) by (apply in_or_app; left; rewrite QQ; apply in_or_app; left; exact Hq).
        assert (NEq : abatch_addr L (qb_slot q) <> lst).
        { rewrite QLST. intros E. apply in_split in Hq. destruct Hq as (qs1 & qs2 & EQl).
          apply (bslots_nodup_split L st X Q CP qs1 q qs2 qz (q_glob Q)); [rewrite QQ, EQl; rewrite <- ?app_assoc; cbn [app]; rewrite <- ?app_assoc; reflexivity|].
          pose proof (bslot_range L st X Q WF CP q INq). pose proof (bslot_range L st X Q WF CP qz ltac:(apply in_or_app; left; rewrite QQ; apply in_or_app; right; left; reflexivity)).
          unfold abatch_addr, aslot_addr in E. rewrite size_of_class_24 in E. clear -E. lia. }
        apply BFR; [exact INq | exact NEq |].
        destruct GLF as [[_ E]|(GD & GQL & [Z0|((qg & Hqg & Eqg) & _)])]; [rewrite E; exact NEq| rewrite Z0; destruct (BGEO q INq) as (_ & _ & F3 & _); clear -F3 RES RHI; lia|].
        rewrite Eqg. intros E. apply in_split in Hq. destruct Hq as (qs1 & qs2 & EQl). apply in_split in Hqg. destruct Hqg as (gs1 & gs2 & EQg).
        apply (bslots_nodup_split L st X Q CP qs1 q (qs2 ++ [qz] ++ gs1) qg gs2); [rewrite QQ, EQl, EQg; rewrite <- ?app_assoc; cbn [app]; rewrite <- ?app_assoc; reflexivity|].
        pose proof (bslot_range L st X Q WF CP q INq). pose proof (bslot_range L st X Q WF CP qg ltac:(apply in_or_app; right; rewrite EQg; apply in_or_app; right; left; reflexivity)).
        unfold abatch_addr, aslot_addr in E. rewrite size_of_class_24 in E. clear -E. lia. }
      assert (ABz' : abatch_cells L m' bl' qz' 0).
      { unfold abatch_cells. cbv zeta. cbn [qb_slot qb_ks b_size b_count b_chunks bl' qz']. rewrite <- QLST. rewrite qhdrs_cons, map_app. cbn [map qhdr]. rewrite QH.
        split; [exact LB'|]. split; [exact LA'|]. split; [| split; [cbn [length]; rewrite Z4; clear; lia| split; [cbn [length]; rewrite Z5; reflexivity| unfold Q_BATCH in *; clear -CNT' Z6; lia]]].
        exists bs. unfold Q_BATCH_BYTES. exact LJ'. }
      assert (ABL' : abatches_to L m' (l ++ [bl']) (ql ++ [qz']) 0).
      { apply abatches_to_app; [exact LNl|]. split; [exact ABl'|]. cbn. split; [exact ABz'| exact I]. }
      assert (CP2 : qcoupled L st2 X' (mkQConc (ql ++ [qz']) (q_glob Q) true (q_pend Q))).
      { subst X'. unfold xfreeS. apply (qcoupled_app_sec L st X Q mb ms n CP st2 l bl ql qz true 0 QL QQ QL2 QG2). }
      subst qz'.
      destruct (Z.lt_ge_cases Q_CACHE (a_qloc_bytes st2)) as [DR|NDRN].
      + (* [comment removed for export] *)
        destruct (DRN DR) as (QL3 & QB3 & QG3 & QGB3).
        assert (GD : g_drain g = true) by (rewrite GDR; apply Z.ltb_lt; rewrite <- QB2; exact DR).
        unfold tcache_post in QC'. rewrite GD in DKP', QC'.
        destruct DKP' as [GC' GLN].
        (* mmap-port (AQDrainKit): the quarantine after the transfer, from the cells *)
        exists (mkQConc [] (q_glob Q ++ (ql ++ [{| qb_slot := qb_slot qz; qb_ks := 0 :: qb_ks qz |}])) true (q_pend Q)).
        apply (aquar_drain qmb B L st2 st' X' (mkQConc (ql ++ [{| qb_slot := qb_slot qz; qb_ks := 0 :: qb_ks qz |}]) (q_glob Q) true (q_pend Q)) m');
          cbn [q_loc q_glob q_ia q_pend].
        * exact QL3.
        * exact QB3.
        * exact QG3.
        * exact QGB3.
        * rewrite QG2. exact LN2.
        * exact QK'.
        * exact QC'.
        * rewrite QG2, QL2, QGB2, QB2.
          rewrite length_app, Nat2Z.inj_add, <- GNB. rewrite length_app. cbn [length].
          replace (Z.of_nat (length l + 1)) with (Z.of_nat (length (a_qloc st))) by (rewrite QL, length_app; cbn; reflexivity).
          rewrite qlast_app by (intros Enil; apply app_eq_nil in Enil; destruct Enil as [_ Enil]; discriminate). rewrite qlast_reslot, <- QQ, <- ELST.
          assert (FE : qfirst L (q_glob Q ++ ql ++ [{| qb_slot := qb_slot qz; qb_ks := 0 :: qb_ks qz |}]) = (if g_full g then g_fst g else qfirst L (q_loc Q))).
          { rewrite GFU, GFST. destruct (a_qglob st) eqn:QG0.
            - replace (q_glob Q) with (@nil qbatchc) by (destruct (q_glob Q); [reflexivity| cbn in LN2; discriminate]). cbn [app]. rewrite qfirst_reslot, <- QQ. reflexivity.
            - apply qfirst_app. destruct (q_glob Q); [cbn in LN2; discriminate| discriminate]. }
          rewrite FE, <- GQB. exact GC'.
        * (* the old global batches, relinked to the old local list *)
          rewrite QG2. rewrite hd_qaddrs by (intros Enil; apply app_eq_nil in Enil; destruct Enil as [_ Enil]; discriminate). rewrite qfirst_reslot, <- QQ.
          apply (abatches_relink L _ m m' (a_qglob st) (q_glob Q) (qfirst L (q_loc Q)) MUn WM LN2 ABG).
          -- exact (qaddrs_nodup_r L (q_loc Q) (q_glob Q) ND2).
          -- intros q Hq NE. assert (INq : In q (q_loc Q ++ q_glob Q)) by (apply in_or_app; right; exact Hq).
             apply BFR; [exact INq | | rewrite EGL; unfold dk_glst; rewrite GD, GL; exact NE].
             rewrite QLST. intros E. apply in_split in Hq. destruct Hq as (gs1 & gs2 & EQg).
             apply (bslots_nodup_split L st X Q CP ql qz gs1 q gs2); [rewrite QQ, EQg; rewrite <- ?app_assoc; cbn [app]; reflexivity|].
             unfold abatch_addr, aslot_addr in E. rewrite size_of_class_24 in E. clear -E. lia.
          -- intros GNE A8 kk HA HK KK0.
             assert (QQg : q_glob Q = removelast (q_glob Q) ++ [List.last (q_glob Q) dummy_qb]) by (apply app_removelast_last; exact GNE).
             set (qg := removelast (q_glob Q)) in *. set (qgz := List.last (q_glob Q) dummy_qb) in *.
             assert (QGLST : qlast L (q_glob Q) = abatch_addr L (qb_slot qgz)) by (rewrite QQg; apply qlast_app1).
             rewrite QGLST in HA, HK. unfold Q_BATCH_BYTES in HK.
             assert (GLS : gl = abatch_addr L (qb_slot qgz)) by (rewrite EGL; unfold dk_glst; rewrite GD, GL, QGLST; reflexivity).
             assert (NGL : abatch_addr L (qb_slot qgz) <> lst).
             { rewrite QLST. intros E. apply (bslots_nodup_split L st X Q CP ql qz qg qgz []); [rewrite QQ, QQg; rewrite <- ?app_assoc; cbn [app]; reflexivity|].
               unfold abatch_addr, aslot_addr in E. rewrite size_of_class_24 in E. clear -E. lia. }
             assert (INgz : In qgz (q_loc Q ++ q_glob Q)) by (apply in_or_app; right; rewrite QQg; apply in_or_app; right; left; reflexivity).
             destruct (BGEO qgz INgz) as (_ & _ & F3 & F4). pose proof (BLST qgz INgz NGL) as DL.
             assert (DE : eb = lst \/ abatch_addr L (qb_slot qgz) + 8192 <= eb \/ eb + 8192 <= abatch_addr L (qb_slot qgz)).
             { destruct EBK as [E|[EA' E]]; [left; exact E| discriminate]. }
             apply Kres; clear -F3 F4 RES RHI DL DE GLS HA HK KK0; lia.
          -- intros GNE. rewrite GFU in GLN.
             destruct (a_qglob st) as [|bg0 lg0] eqn:QG0; [exfalso; destruct (q_glob Q); [apply GNE; reflexivity| cbn in LN2; discriminate]|].
             cbv iota beta in GLN. rewrite GL in GLN. exact GLN.
        * rewrite QL2. exact ABL'.
        * exact IA'.
        * exact CP2.
        * exact NUM'.
      + (* [comment removed for export] *)
        pose proof (NDR NDRN) as EST. 
        assert (GD : g_drain g = false) by (rewrite GDR; apply Z.ltb_ge; rewrite <- QB2; exact NDRN).
        unfold tcache_post in QC'. rewrite GD in DKP', QC'.
        exists (mkQConc (ql ++ [{| qb_slot := qb_slot qz; qb_ks := 0 :: qb_ks qz |}]) (q_glob Q) true (q_pend Q)). unfold AQUAR_mb. cbn [q_loc q_glob q_ia].
        rewrite EST, QL2, QG2, QB2, QGB2.
        split; [exact QK'|]. split; [| split; [| split; [exact IA'| split]]].
        * split; [| exact ABL'].
          rewrite length_app, qfirst_reslot, qlast_reslot, <- QQ, <- ELST. cbn [length].
          replace (Z.of_nat (length l + 1)) with (Z.of_nat (length (a_qloc st))) by (rewrite QL, length_app; cbn; reflexivity). exact QC'.
        * split; [rewrite <- GNB, <- GFST, <- GL, <- GQB; exact DKP'|].
          unfold abatches. eapply abatches_to_frame; [exact MUn | exact WM | exact ABG |].
          intros q Hq. assert (INq : In q (q_loc Q ++ q_glob Q)) by (apply in_or_app; right; exact Hq).
          assert (NEq : abatch_addr L (qb_slot q) <> lst).
          { rewrite QLST. intros E. apply in_split in Hq. destruct Hq as (gs1 & gs2 & EQg).
            apply (bslots_nodup_split L st X Q CP ql qz gs1 q gs2); [rewrite QQ, EQg; rewrite <- ?app_assoc; cbn [app]; reflexivity|].
            pose proof (bslot_range L st X Q WF CP q INq). pose proof (bslot_range L st X Q WF CP qz ltac:(apply in_or_app; left; rewrite QQ; apply in_or_app; right; left; reflexivity)).
            unfold abatch_addr, aslot_addr in E. rewrite size_of_class_24 in E. clear -E. lia. }
          apply BFR; [exact INq | exact NEq | rewrite EGL; unfold dk_glst; rewrite GD; exact NEq].
        * first [rewrite EST | idtac]. exact CP2.
        * first [rewrite <- EST | idtac]. exact NUM'.
    - (* [comment removed for export] *)
      destruct (NEWF eq_refl) as (NK24 & NB24 & KK24 & NIB & JK24 & FK & CIN & POS).
      destruct EKP as (C24' & [stj' SJ'] & NBc & NAc & [bs NJc] & OLDc).
      assert (EAPP : enq_app st1 ch = None).
      { destruct (enq_app st1 ch) as [sx|] eqn:EAPP; [exfalso| reflexivity].
        assert (EA1 : enq_is_app st1 = true) by (apply (proj2 (enq_is_app_spec st1 ch)); eexists; exact EAPP).
        change (enq_is_app st1) with (enq_is_app st) in EA1. congruence. }
      set (nbt := mkABatch 1 (n + 8192) [ch]) in *.
      set (qn := mkQB k24 [0]) in *.
      assert (Q2 : a_qloc st2 = a_qloc st ++ [nbt] /\ a_qloc_bytes st2 = a_qloc_bytes st + (n + 8192) /\ a_qglob st2 = a_qglob st /\ a_qglob_bytes st2 = a_qglob_bytes st).
      { subst st2. unfold st_enq. rewrite EAPP. pose proof (enq_new_core ch st1) as (_ & E1 & E2 & _ & E3 & E4 & _).
        rewrite E1, E2, E3, E4. subst st1 nbt. unfold ch. cbn [a_qloc a_qloc_bytes a_qglob a_qglob_bytes set_live chunk_size]. fold ch. unfold Q_BATCH_BYTES.
        split; [reflexivity|]. split; [clear; lia|]. split; reflexivity. }
      destruct Q2 as (QL2 & QB2 & QG2 & QGB2).
      assert (FSTE : (if match a_qloc st with [] => false | _ :: _ => true end then qfirst L (q_loc Q) else abatch_addr L k24) = qfirst L (q_loc Q ++ [qn])).
      { rewrite qfirst_app_r. subst qn; cbn [qb_slot]. generalize LN1. clear. generalize (a_qloc st) (q_loc Q).
        intros [|x1 r1] [|x2 r2] LL; cbn in LL; first [reflexivity | discriminate]. }
      rewrite FSTE in QC'. rewrite FSTE in DKP'.
      assert (QLST' : qlast L (q_loc Q ++ [qn]) = abatch_addr L k24) by (subst qn; apply qlast_app1).
      (* [comment removed for export] *)
      assert (GNL : forall q, In q (q_glob Q) -> abatch_addr L (qb_slot q) <> lst).
      { intros q Hq E. assert (INq : In q (q_loc Q ++ q_glob Q)) by (apply in_or_app; right; exact Hq).
        destruct LSTF as [Z0|((q' & Hq' & Eq') & _)].
        - destruct (BGEO q INq) as (_ & _ & F3 & _). clear -F3 RES RHI E Z0. lia.
        - apply in_split in Hq. destruct Hq as (gs1 & gs2 & EQg). apply in_split in Hq'. destruct Hq' as (qs1 & qs2 & EQl).
          apply (bslots_nodup_split L st X Q CP qs1 q' (qs2 ++ gs1) q gs2); [rewrite EQl, EQg; rewrite <- ?app_assoc; cbn [app]; rewrite <- ?app_assoc; reflexivity|].
          pose proof (bslot_range L st X Q WF CP q INq). pose proof (bslot_range L st X Q WF CP q' ltac:(apply in_or_app; left; rewrite EQl; apply in_or_app; right; left; reflexivity)).
          rewrite Eq' in E. unfold abatch_addr, aslot_addr in E. rewrite size_of_class_24 in E. clear -E. lia. }
      (* [comment removed for export] *)
      assert (ABO' : abatches_to L m' (a_qloc st) (q_loc Q) (abatch_addr L k24)).
      { destruct (a_qloc st) as [|b0 l0] eqn:QL0.
        - replace (q_loc Q) with (@nil qbatchc) by (destruct (q_loc Q); [reflexivity| cbn in LN1; discriminate]). exact I.
        - cbv iota beta in OLDc. destruct OLDc as [OLD1 OLD2]. rewrite <- QL0 in *.
          assert (LNE : a_qloc st <> []) by (rewrite QL0; discriminate).
          assert (QL : a_qloc st = removelast (a_qloc st) ++ [List.last (a_qloc st) dummy_batch]) by (apply app_removelast_last; exact LNE).
          assert (LQ : (0 < length (q_loc Q))%nat) by (rewrite LN1, QL0; cbn; clear; lia).
          assert (QQ : q_loc Q = removelast (q_loc Q) ++ [List.last (q_loc Q) dummy_qb]) by (apply app_removelast_last; destruct (q_loc Q); [cbn in LQ; clear -LQ; lia| discriminate]).
          set (l := removelast (a_qloc st)) in *. set (bl := List.last (a_qloc st) dummy_batch) in *.
          set (ql := removelast (q_loc Q)) in *. set (qz := List.last (q_loc Q) dummy_qb) in *.
          assert (LNl : length ql = length l) by (rewrite QQ, QL, !length_app in LN1; cbn in LN1; clear -LN1; lia).
          assert (QLST : lst = abatch_addr L (qb_slot qz)) by (rewrite ELST, QQ; apply qlast_app1).
          assert (FULL : b_count bl = Q_BATCH).
          { pose proof EA as EA0. unfold enq_is_app in EA0. rewrite QL, rev_unit in EA0. cbv iota beta in EA0.
            revert EA0. destruct (Z.eqb_spec (b_count bl) Q_BATCH) as [E|NE]; intros EA0; [exact E| discriminate]. }
          unfold abatches in ABL. rewrite QL, QQ in ABL. apply abatches_to_app in ABL; [| exact LNl]. destruct ABL as [ABl ABz].
          cbn [abatches_to qaddrs map hd] in ABz. destruct ABz as [(Z1 & Z2 & Z3 & Z4 & Z5 & Z6) _].
          rewrite QL, QQ. apply abatches_to_app; [exact LNl|]. split.
          + cbn [qaddrs map hd]. eapply abatches_to_frame; [exact MUn | exact WM | exact ABl |].
            intros q Hq. assert (INq : In q (q_loc Q ++ q_glob Q)) by (apply in_or_app; left; rewrite QQ; apply in_or_app; left; exact Hq).
            assert (NEq : abatch_addr L (qb_slot q) <> lst).
            { rewrite QLST. intros E. apply in_split in Hq. destruct Hq as (qs1 & qs2 & EQl).
              apply (bslots_nodup_split L st X Q CP qs1 q qs2 qz (q_glob Q)); [rewrite QQ, EQl; rewrite <- ?app_assoc; cbn [app]; rewrite <- ?app_assoc; reflexivity|].
              pose proof (bslot_range L st X Q WF CP q INq). pose proof (bslot_range L st X Q WF CP qz ltac:(apply in_or_app; left; rewrite QQ; apply in_or_app; right; left; reflexivity)).
              unfold abatch_addr, aslot_addr in E. rewrite size_of_class_24 in E. clear -E. lia. }
            apply BFR; [exact INq | exact NEq |].
            destruct GLF as [[_ E]|(GD & GQL & [Z0|((qg & Hqg & Eqg) & _)])]; [rewrite E; exact NEq| rewrite Z0; destruct (BGEO q INq) as (_ & _ & F3 & _); clear -F3 RES RHI; lia|].
            rewrite Eqg. intros E. apply in_split in Hq. destruct Hq as (qs1 & qs2 & EQl). apply in_split in Hqg. destruct Hqg as (gs1 & gs2 & EQg).
            apply (bslots_nodup_split L st X Q CP qs1 q (qs2 ++ [qz] ++ gs1) qg gs2); [rewrite QQ, EQl, EQg; rewrite <- ?app_assoc; cbn [app]; rewrite <- ?app_assoc; reflexivity|].
            pose proof (bslot_range L st X Q WF CP q INq). pose proof (bslot_range L st X Q WF CP qg ltac:(apply in_or_app; right; rewrite EQg; apply in_or_app; right; left; reflexivity)).
            unfold abatch_addr, aslot_addr in E. rewrite size_of_class_24 in E. clear -E. lia.
          + cbn [abatches_to]. split; [| exact I].
            unfold abatch_cells. cbv zeta. change (hd (abatch_addr L k24) (qaddrs L [])) with (abatch_addr L k24). rewrite <- QLST.
            split; [rewrite FULL; exact OLD1|]. split; [exact OLD2|]. split; [| split; [exact Z4| split; [exact Z5| exact Z6]]].
            rewrite FULL. replace (Q_BATCH_BYTES - 24 - 8 * Q_BATCH) with 0 by reflexivity. unfold Q_BATCH. apply junk_nil; (destruct LSTF as [Z0|(_ & _ & _ & F3 & F4)]; [clear -Z0; lia | atop_facts; clear -F3 F4 RES RHI; lia]). }
      (* [comment removed for export] *)
      assert (ABN' : abatch_cells L m' nbt qn 0).
      { unfold abatch_cells. cbv zeta. subst nbt qn. cbn [qb_slot qb_ks b_size b_count b_chunks]. rewrite qhdrs_cons. cbn [qhdrs app map qhdr]. rewrite QH.
        split; [exact NBc|]. split; [exact NAc|]. split; [exists bs; unfold Q_BATCH_BYTES; exact NJc|]. split; [reflexivity|]. split; [reflexivity| unfold Q_BATCH; clear; lia]. }
      assert (ABL' : abatches_to L m' (a_qloc st ++ [nbt]) (q_loc Q ++ [qn]) 0).
      { apply abatches_to_app; [exact LN1|]. split; [cbn [qaddrs map hd]; subst qn; cbn [qb_slot]; exact ABO'|]. cbn [abatches_to]. split; [exact ABN'| exact I]. }
      assert (CP2 : qcoupled L st2 X' (mkQConc (q_loc Q ++ [qn]) (q_glob Q) true (q_pend Q))).
      { subst X' qn nbt. rewrite ?EA. unfold xfreeS. cbv iota beta.
        apply (qcoupled_new_sec L st X Q mb ms n WF CP st2 k24 (c_count (get_cls st K_BATCH_CLASS)) (n + 8192) true 0 eq_refl POS NK24 QL2 QG2). }
      destruct (Z.lt_ge_cases Q_CACHE (a_qloc_bytes st2)) as [DR|NDRN].
      + (* [comment removed for export] *)
        destruct (DRN DR) as (QL3 & QB3 & QG3 & QGB3).
        assert (GD : g_drain g = true) by (rewrite GDR; apply Z.ltb_lt; rewrite <- QB2; exact DR).
        unfold tcache_post in QC'. rewrite GD in DKP', QC'.
        destruct DKP' as [GC' GLN].
        (* mmap-port (AQDrainKit): the quarantine after the transfer, from the cells *)
        exists (mkQConc [] (q_glob Q ++ (q_loc Q ++ [qn])) true (q_pend Q)).
        apply (aquar_drain qmb B L st2 st' X' (mkQConc (q_loc Q ++ [qn]) (q_glob Q) true (q_pend Q)) m'); cbn [q_loc q_glob q_ia q_pend].
        * exact QL3.
        * exact QB3.
        * exact QG3.
        * exact QGB3.
        * rewrite QG2. exact LN2.
        * exact QK'.
        * exact QC'.
        * rewrite QG2, QL2, QGB2, QB2.
          rewrite length_app, Nat2Z.inj_add, <- GNB. rewrite length_app. cbn [length]. rewrite Nat2Z.inj_add. change (Z.of_nat 1) with 1.
          rewrite qlast_app by (intros Enil; apply app_eq_nil in Enil; destruct Enil as [_ Enil]; discriminate). rewrite QLST'.
          assert (FE : qfirst L (q_glob Q ++ q_loc Q ++ [qn]) = (if g_full g then g_fst g else qfirst L (q_loc Q ++ [qn]))).
          { rewrite GFU, GFST. destruct (a_qglob st) eqn:QG0.
            - replace (q_glob Q) with (@nil qbatchc) by (destruct (q_glob Q); [reflexivity| cbn in LN2; discriminate]). reflexivity.
            - apply qfirst_app. destruct (q_glob Q); [cbn in LN2; discriminate| discriminate]. }
          rewrite FE, <- GQB. exact GC'.
        * (* the old global batches, relinked to the old local list *)
          rewrite QG2. rewrite hd_qaddrs by (intros Enil; apply app_eq_nil in Enil; destruct Enil as [_ Enil]; discriminate).
          apply (abatches_relink L _ m m' (a_qglob st) (q_glob Q) (qfirst L (q_loc Q ++ [qn])) MUn WM LN2 ABG).
          -- exact (qaddrs_nodup_r L (q_loc Q) (q_glob Q) ND2).
          -- intros q Hq NE. assert (INq : In q (q_loc Q ++ q_glob Q)) by (apply in_or_app; right; exact Hq).
             apply BFR; [exact INq | exact (GNL q Hq) | rewrite EGL; unfold dk_glst; rewrite GD, GL; exact NE].
          -- intros GNE A8 kk HA HK KK0.
             assert (QQg : q_glob Q = removelast (q_glob Q) ++ [List.last (q_glob Q) dummy_qb]) by (apply app_removelast_last; exact GNE).
             set (qg := removelast (q_glob Q)) in *. set (qgz := List.last (q_glob Q) dummy_qb) in *.
             assert (QGLST : qlast L (q_glob Q) = abatch_addr L (qb_slot qgz)) by (rewrite QQg; apply qlast_app1).
             rewrite QGLST in HA, HK. unfold Q_BATCH_BYTES in HK.
             assert (GLS : gl = abatch_addr L (qb_slot qgz)) by (rewrite EGL; unfold dk_glst; rewrite GD, GL, QGLST; reflexivity).
             assert (INgzg : In qgz (q_glob Q)) by (rewrite QQg; apply in_or_app; right; left; reflexivity).
             assert (INgz : In qgz (q_loc Q ++ q_glob Q)) by (apply in_or_app; right; exact INgzg).
             pose proof (GNL qgz INgzg) as NGL.
             destruct (BGEO qgz INgz) as (_ & _ & F3 & F4). pose proof (BLST qgz INgz NGL) as DL.
             pose proof (KDIS qgz INgz eq_refl) as DE.
             apply Kres; clear -F3 F4 RES RHI DL DE EEB GLS HA HK KK0; lia.
          -- intros GNE. rewrite GFU in GLN.
             destruct (a_qglob st) as [|bg0 lg0] eqn:QG0; [exfalso; destruct (q_glob Q); [apply GNE; reflexivity| cbn in LN2; discriminate]|].
             cbv iota beta in GLN. rewrite GL in GLN. exact GLN.
        * rewrite QL2. exact ABL'.
        * exact IA'.
        * exact CP2.
        * exact NUM'.
      + (* [comment removed for export] *)
        pose proof (NDR NDRN) as EST.
        assert (GD : g_drain g = false) by (rewrite GDR; apply Z.ltb_ge; rewrite <- QB2; exact NDRN).
        unfold tcache_post in QC'. rewrite GD in DKP', QC'.
        exists (mkQConc (q_loc Q ++ [qn]) (q_glob Q) true (q_pend Q)). unfold AQUAR_mb. cbn [q_loc q_glob q_ia].
        rewrite EST, QL2, QG2, QB2, QGB2.
        split; [exact QK'|]. split; [| split; [| split; [exact IA'| split]]].
        * split; [| exact ABL'].
          rewrite length_app. cbn [length]. rewrite Nat2Z.inj_add. change (Z.of_nat 1) with 1. rewrite QLST'. exact QC'.
        * split; [rewrite <- GNB, <- GFST, <- GL, <- GQB; exact DKP'|].
          unfold abatches. eapply abatches_to_frame; [exact MUn | exact WM | exact ABG |].
          intros q Hq. assert (INq : In q (q_loc Q ++ q_glob Q)) by (apply in_or_app; right; exact Hq).
          apply BFR; [exact INq | exact (GNL q Hq) | rewrite EGL; unfold dk_glst; rewrite GD; exact (GNL q Hq)].
        * first [rewrite EST | idtac]. exact CP2.
        * first [rewrite <- EST | idtac]. exact NUM'. }
  (* [comment removed for export] *)
  assert (HBK : forall blk, In blk (lb_remove p LB) -> disjoint_from (WfS (bv_unsigned sp) (al_t L) UB gq (al_nodes L) (al_store L) lst eb gl) (ab_addr blk) (ab_size blk)).
  { intros [[q|cls] A' n'] Hin; cbn [ab_addr ab_size]; apply (proj1 (In_lb_remove p LB _)) in Hin; destruct Hin as [Hin NEp]; cbn [ab_kind] in NEp.
    - destruct (proj1 BL q A' n' Hin) as [(b & Hb & Sb & Ub & Nb)|(mb' & msz' & Lp & EUA & Gs)].
      + destruct (busy_slot_range L st X b WF Hb) as [HCb HKb].
        pose proof (awf_fits L st X b WF Hb) as FIT. unfold xb_fits in FIT. rewrite Sb in FIT.
        pose proof (busy_of_In_nodup L st X b WF Hb) as BOF.
        unfold xb_user, xb_alloc in Ub. subst A' n'.
        set (cb := xb_class b) in *. set (kb := xb_slot b) in *.
        pose proof (slot_geo L st X cb kb ALO WF HCb HKb) as (T16 & TM16 & TAL & P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & _).
        assert (DQ : forall q', In q' (q_loc Q ++ q_glob Q) ->
            aslot_addr L cb kb + size_of_class cb <= abatch_addr L (qb_slot q') \/ abatch_addr L (qb_slot q') + 8192 <= aslot_addr L cb kb).
        { intros q' Hq'. destruct (bslot_busy L st X Q CP q' Hq') as (yq & Hyq & Syq & Cyq & Kyq).
          assert (NE : cb <> K_BATCH_CLASS \/ kb <> qb_slot q').
          { destruct (Z.eq_dec cb K_BATCH_CLASS) as [E1|NE0]; [| left; exact NE0]. right. intros E2.
            pose proof (busy_of_In_nodup L st X yq WF Hyq) as BY. rewrite Cyq, Kyq, <- E1, <- E2, BOF in BY. injection BY as EE. subst yq. rewrite Sb in Syq. discriminate. }
          pose proof (slots_sep_any L st X cb kb K_BATCH_CLASS (qb_slot q') ALO WF HCb (K24) HKb (bslot_range L st X Q WF CP q' Hq') NE) as D.
          rewrite size_of_class_24 in D. unfold abatch_addr. exact D. }
        assert (DK24 : enq_is_app st = false -> aslot_addr L cb kb + size_of_class cb <= abatch_addr L k24 \/ abatch_addr L k24 + 8192 <= aslot_addr L cb kb).
        { intros EAx. destruct (NEWF EAx) as (_ & NBk & KK & _).
          assert (NE : cb <> K_BATCH_CLASS \/ kb <> k24).
          { destruct (Z.eq_dec cb K_BATCH_CLASS) as [E1|NE0]; [| left; exact NE0]. right. intros E2. rewrite <- E1, <- E2, BOF in NBk. discriminate. }
          pose proof (slots_sep_any L st X cb kb K_BATCH_CLASS k24 ALO WF HCb (K24) HKb KK NE) as D.
          rewrite size_of_class_24 in D. unfold abatch_addr. exact D. }
        assert (DL : lst = 0 \/ aslot_addr L cb kb + size_of_class cb <= lst \/ lst + 8192 <= aslot_addr L cb kb).
        { destruct LSTF as [Z0|((q' & Hq' & Eq') & _)]; [left; exact Z0| right]. rewrite Eq'. apply DQ. apply in_or_app; left; exact Hq'. }
        assert (DE : eb = lst \/ aslot_addr L cb kb + size_of_class cb <= eb \/ eb + 8192 <= aslot_addr L cb kb).
        { destruct EBK as [E|[EAx E]]; [left; exact E| right]. rewrite E. exact (DK24 EAx). }
        assert (DG : gl = lst \/ gl = 0 \/ aslot_addr L cb kb + size_of_class cb <= gl \/ gl + 8192 <= aslot_addr L cb kb).
        { destruct GLF as [[_ E]|(_ & _ & [Z0|((q' & Hq' & Eq') & _)])]; [left; exact E| right; left; exact Z0| right; right].
          rewrite Eq'. apply DQ. apply in_or_app; right; exact Hq'. }
        apply Kres; [clear -P5 RSP FIT; lia | clear -P6 RSP FIT; unfold K_SPACE_SIZE in *; lia | clear -FIT; lia
                    | clear -DL FIT P5 RSP RES RHI; lia | clear -DE DL FIT P5 RSP RES RHI; lia | clear -DG DL FIT P5 RSP RES RHI; lia].
      + (* [comment removed for export] *)
        assert (NEq : q <> p) by (intros ->; apply NEp; reflexivity).
        assert (NEc : CSec mb' msz' n' <> ch).
        { intros E. apply NOTL. exists q. rewrite ELIVE, lookup_delete_ne by (intros E'; exact (NEq (eq_sym E'))). rewrite <- E. exact Lp. }
        assert (INc : In (CSec mb' msz' n') (sec_chunks_of st)) by (eapply live_sec_in; exact Lp).
        assert (INs : In ch (sec_chunks_of st)) by (eapply Permutation_in; [exact PO| eapply nth_error_In; exact NTH]).
        destruct WD as [_ DJ]. destruct (DJ _ _ INc INs NEc) as [Dc|Dc]; unfold ch in Dc; cbn [sec_mb sec_ms] in Dc.
        all: cbn [sec_wf1] in Gs; destruct Gs as (Gs1 & Gs2 & Gs3 & Gs4 & Gs5 & Gs6 & (Ct & Cc & Cr & Cp & Cn & Cs & Cf & Cd)).
        all: pose proof (sec_facts n' ltac:(clear -Gs5; lia) Gs6) as SF; subst A'; unfold SEC_UOFF, K_HIGH_MEM in *.
        all: unfold ablk, KLS, AIMG_HI in Gs2.   (* [comment removed for export] *)
        all: apply Kobj; [clear -Gs2 Gs4 Gs5 SF; lia| clear -Gs3 Gs4 Gs5 SF; lia| clear -Gs5; lia| clear -Gs4 Gs5 SF Ct; lia| clear -Gs4 Gs5 SF Cr; lia| clear -Gs4 Gs5 SF Cn; lia| clear -Gs4 Gs5 SF Cs; lia| clear -Gs4 Gs5 SF Dc; lia].
    - destruct (FKD cls A' n' Hin) as (K1 & K2 & K3). unfold K_HIGH_MEM in *.
      pose proof D_t_f as DTF; unbox DTF. pose proof D_f_res as DFR; unbox DFR. pose proof D_n_f as DNF; unbox DNF. pose proof D_s_f as DSF; unbox DSF.
      apply Kobj; [clear -K1 K3 FKO FKi FBND; lia | clear -K3 FKO FKi FBND; lia | exact K2 | clear -K1 K3 DTF; lia
                  | clear -K1 K3 DFR; lia | clear -K1 K3 DNF; lia | clear -K1 K3 DSF; lia | clear -K1 K3 SC_f; lia]. }
  assert (HFS : forall cls FA sz, In (mkABlock (ABFake cls) FA sz) (lb_remove p LB) -> forall a', FA <= a' < FA + sz ->
      disjoint_from (WfS (bv_unsigned sp) (al_t L) UB gq (al_nodes L) (al_store L) lst eb gl) (shad a') 1).
  { intros cls FA sz Hin a' Ha'. apply (proj1 (In_lb_remove p LB _)) in Hin. destruct Hin as [Hin _].
    destruct (FKD cls FA sz Hin) as (K1 & K2 & K3). unfold K_HIGH_MEM in *.
    assert (FAL8 : al_fake L mod 8 = 0) by (destruct FKO as [F8 _]; clear -F8; Z.div_mod_to_equations; lia).
    apply Kshad; [rewrite shad_div; unfold ASHOFF, AIMG_HI; clear -K1 FKO FKi FBND Ha'; Z.div_mod_to_equations; lia
                 | rewrite shad_div; unfold ASHOFF; clear -K3 FKO FKi FBND Ha'; Z.div_mod_to_equations; lia | clear; lia |].
    rewrite SHE. destruct SC_f as [D|D].
    - right. pose proof (shad_sep _ _ _ D MAL8) as HH. rewrite shlen_div in HH.
      pose proof (shad_mono (al_fake L) a' ltac:(clear -K1 Ha'; lia)) as MM. clear -HH MM SHL. lia.
    - left. pose proof (shad_sep _ _ _ D FAL8) as HH. rewrite (shad_div a'), (shad_div (al_fake L)), shlen_div in *.
      clear -HH Ha' K3 FAL8. Z.div_mod_to_equations. lia. }
  (* [comment removed for export] *)
  split.
  { eapply (aheap_pres_freeS CI); [exact KF | exact CI_OK | exact MUn | exact WM | exact HBK | exact HFS]. }
  split; [exact ALO|].
  split. { pose proof ARNG as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & RCl & RPA & RSC & RPSH).
           unfold arng. repeat (split; [assumption|]). split; [| split; [rewrite ENRES; exact RPA| split; [eapply RSEC_perm; [apply Permutation_sym; exact PD| exact RSC]| exact RPSH]]].
           intros c' Hc'. cbv zeta. destruct (Z.eq_dec c' K_BATCH_CLASS) as [->|NE]; [rewrite M24a, M24d; exact (RCl K_BATCH_CLASS Hc')| rewrite (GCo' c' NE); exact (RCl c' Hc')]. }
  split; [| exact HFK'].
  destruct HQ' as [Q' HQ'].
  exists X', Q'. split; [| split; [exact HQ'| exact BL']].
  split; [exact WF'|]. split; [exact RT'|]. split; [exact INST'|]. split; [exact THR'|]. split; [exact CLS'|].
  split; [exact I|]. split; [exact HS'|]. split; [exact DEP'|]. split; [exact HRO'|]. split; [exact HRT2'|]. split; [exact AVL'| exact RT3'].
Qed.

(* mmap-port (store_rec): the laid store_freeS, now store_freeS_gen at (0, qnum): qnum_free gives the bound from the
   no-recycle premise, and the quarantine goes back into AREP's hole *)
Theorem store_freeS : store_freeS_stmt DI AFK CI.
Proof.
  unfold store_freeS_stmt. intros L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st LB X Q p mb ms n b1 ctx A lo k24 stj chunks.
  cbv zeta. intros ALO ARNG AR AQ BL HFK LIVE HIN NQM HDR B1 B13 CTX NEWF NOREC EK DK CEIL LO ms' PM.
  destruct (free_fast_mem DI L _ _ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc _ _ _ _ _ _ _ _ _ lo m ms' PM)
    as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & ST' & PMm).
  pose proof PMm as PMm0. destruct PMm0 as (_ & _ & _ & _ & MI' & _).
  pose proof AQ as AQ0. destruct AQ0 as (_ & _ & _ & _ & _ & NUM).
  pose proof AR as AR0. destruct AR0 as (WF & _).
  destruct (freed_block_sec L st X LB p mb ms n A n WF BL HIN LIVE) as (_ & _ & WFch).
  destruct (sec_wf1_facts' L mb ms n WFch) as (_ & _ & _ & _ & NB & _).
  pose proof (qnum_free st p (CSec mb ms n) NUM ltac:(cbn [chunk_size]; clear -NB; lia) NOREC) as (NUM' & _).
  destruct (store_freeS_gen 0 qnum L RNG sp m st LB X Q p mb ms n b1 ctx A lo k24 stj chunks
              ALO ARNG AR AQ BL HFK LIVE HIN NQM HDR B1 B13 CTX NEWF NUM' EK CEIL LO m' PMm) as (APR & AH).
  split; [apply AFpZone.fpk_refl|].   (*         (the release path): afree_post's AFpZone.fpk *)
  exists t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
  split; [reflexivity|]. split; [exact MI'|]. split; [exact ST'|]. split; [exact APR|].
  apply (AHEAP_mb_P (AHQ DI ASEC_of AFK)); [intros L0 st0 X0 m0 HQ0; exact HQ0| exact AH].
Qed.

(* [comment removed for export] *)
Definition afree_sec_fastP := afree_sec_fast DI AFK CI store_freeS.
End S.
End CANSEC1.
