(*                      (lent reviewer for          ,                   ): AU SPEED EDITION of                           =          's AU port with the A twin's image-free proof / settings hunks (                                ;                     PATH / IMAGE / header lines from the AU port, PROOF / SETTINGS from the A twin; no statement line changed); the AU side kept for the image-tied hunks at the twin's A l.23-23, A l.65-66, A l.72-72. Unbuilt: for           to adopt, build and publish. *)
(*            (shared C5               , rules                ):                            ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* BOTH-image text Both/DUA/Zi/A_infwWh.v (b5 (                ), seat of             ,           ), handed in in
                         NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a twin by conversion from today's template: Require lines and module paths of bound texts
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(* reloc14 16026f3946078073f5c7d04556d2ca8e *)
(* g-residue (inflate() G6 cases G / D,           ): the heap at updatewindow's entry, for the UWC socket's PRE.
   x_heap0 is the first half of A_infwX5.x_heap (case R's exit): AHEAP over the list with the hbuf fake frame at m'
   (after __asan_stack_malloc_0) gives AHEAP over the same list at the body's memory M' by frame_sh_a. The fake frame
   is not released yet, since updatewindow is called from inside the body. The proof is x_heap's, cut before the
   release. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells Mem Step.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_CallF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwEntry. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwX1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwX5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZIBA Require IbPostA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (*           port (   ): FAKESZ / 8 as addr! (AFake_iface.FAKESZ / 8) *)
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).   (*                local, no leak, as the placed A twin (          r2) *)
(*                speed (proof only,       ): A_infwX1.kill_not_x in steps, so that no one sentence holds all the ranges
   (one case sentence was 2.10 s u at load 82): kwh_pre, intros, then kwh_step a few ranges per sentence, kwh_end *)
Local Ltac kwh_pre := try unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_out, stk_out,
                                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwEntry.fk_scrA;
  cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges app].
Local Ltac kwh_step D := destruct D as [D|D]; [A_infwX1.kill_x|].
Local Ltac kwh_end D := match type of D with False => destruct D | _ => A_infwX1.kill_x end.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
Local Notation FKBo0 F := (ABase.mkABlock (ABase.ABFake 0) F (AFake_iface.fk_fsize 0)).

Section XH0.
Context {rc : runConstT}.
Variable AI : AMalloc_iface.AMallocIface.
Local Notation AHEAPa := (AMalloc_iface.AHEAP AI).
Local Notation CI := (AMalloc_iface.aci AI).
Hypothesis FSH : A_infwX5.frame_sh_aX AI.

Lemma x_heap0 : forall (L : ABase.alayout) (RNG : footprint) (st : AsanCtrl.astate) (LBk : list ABase.ablock)
    (m' M' : mem) (R0 : bvmap 5 word) (sp lo pv S inp outp W n ocap WN flush TOT0 F flagp put1 : Z),
  let v := A_infwEntry.infw_cvA R0 sp pv S inp outp W n ocap WN flush TOT0 F L in
  AHEAPa L RNG st (FKBo0 F :: LBk) m' ->
  (forall x : word, ~ InflA_CallF.bodyXA v 0 put1 (bv_unsigned x) -> ~ (W <= bv_unsigned x < W + WN) -> M' x = m' x) ->
  (forall x, m' x <> None -> M' x <> None) ->
  (forall a, ABase.al_fake L + 88 <= a < ABase.al_fake L + 97 -> M' (wa a) = m' (wa a)) ->
  (forall c pos, 0 <= c < AFake_iface.FK_NCLS -> 0 <= pos < AFake_iface.fk_nframes c ->
     M' (wa (AFake_iface.fk_flag L c pos)) = m' (wa (AFake_iface.fk_flag L c pos))) ->
  A_infwX1.xlayA L sp F flagp -> ATOP + 4096 <= lo -> lo + 17152 <= sp ->
  0 <= put1 <= ocap -> 0 <= WN ->
  A_infwX5.inblkA (FKBo0 F :: LBk) S 7176 -> A_infwX5.inblkA (FKBo0 F :: LBk) pv 112 ->
  (0 < ocap -> A_infwX5.inblkA (FKBo0 F :: LBk) outp ocap) -> (0 < WN -> A_infwX5.inblkA (FKBo0 F :: LBk) W WN) ->
  AHEAPa L RNG st (FKBo0 F :: LBk) M'.
Proof using FSH.   (*           R-pin (            (b)): the list its proof uses *)
  intros L RNG st LBk m' M' R0 sp lo pv S inp outp W n ocap WN flush TOT0 F flagp put1 v HP BF GR HS FS LY ALO LOSP
    PU WN0 BS BP BO BW.
  pose proof LY as (SP16 & SPr & F1 & F2 & F64 & FLr & AF0).
  pose proof (InflMem6a.fa_ofA_bounds sp) as (Fa1 & Fa2). unfold InflCtx6a.IA_SAVE in Fa1.
  set (FA := InflCtx6a.fa_ofA sp) in *.
  destruct (IbPostA.mod_ex FA 32 ltac:(lia) Fa2) as (qa & Eqa).
  destruct (IbPostA.mod_ex F 64 ltac:(lia) F64) as (qf & Eqf).
  destruct (IbPostA.fake_al L) as (qk & Eqk).
  pose proof (IbPostA.sh_rng (FA - 16384)) as RA. pose proof (IbPostA.sh_rng F) as RF.
  pose proof (IbPostA.sh_rng (ABase.al_fake L)) as RK.
  assert (E2048 : Z.of_nat (nshz (FA - 16384) 16384) = 2048).
  { replace (FA - 16384) with (8 * (4 * qa - 2048)) by lia. change 16384 with (8 * 2048).
    apply IbPostA.nshz_al8; lia. }
  assert (EKS : AFake_iface.FAKESZ = 11571200) by reflexivity.
  assert (EKS8 : AFake_iface.FAKESZ / 8 = (addr! (AFake_iface.FAKESZ / 8))) by reflexivity.
  assert (ESL : AsanEmbed.shlen AFake_iface.FAKESZ = (addr! (AFake_iface.FAKESZ / 8))) by reflexivity.
  assert (ESH : AsanEmbed.shad (ABase.al_fake L) = shadow_of (ABase.al_fake L)) by apply IbPostA.shad_shadow.
  set (IO := if 0 <? ocap then (outp, outp + ocap) else (FA - 16384, FA - 16384)).
  set (IW := if 0 <? WN then (W, W + WN) else (FA - 16384, FA - 16384)).
  set (WL := [(FA - 16384, sp); (shadow_of (FA - 16384), shadow_of (FA - 16384) + 2048);
              (ABase.al_fake L, ABase.al_fake L + AFake_iface.FAKESZ);
              (shadow_of (ABase.al_fake L), shadow_of (ABase.al_fake L) + (addr! (AFake_iface.FAKESZ / 8)));
              (S, S + 7176); (pv, pv + 112); IO; IW]).
  assert (HM : AHEAPa L RNG st (FKBo0 F :: LBk) M').
  { apply (FSH L RNG st (FKBo0 F :: LBk) m' M' WL HP).
    - (* the body's writes lie in WL *)
      intros x Hout. apply BF.
      + unfold WL, IO, IW in Hout.
        (*           SPEED (proof only): the same tactics, one sentence per case of the two tests *)
        destruct (Z.ltb_spec 0 ocap); destruct (Z.ltb_spec 0 WN).
        1: (cbn [outside] in Hout; destruct Hout as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & _);
            unfold InflA_CallF.bodyXA; subst v;
            cbn [A_infwEntry.infw_cvA InflCtx6a.ca_sp InflCtx6a.ca_NF InflCtx6a.ca_CSP InflCtx6a.ca_S InflCtx6a.ca_ZP
                 InflCtx6a.ca_P0 InflCtx6a.ca_SCR];
            unfold InflCtx6a.IA_CSTK; fold FA; A_infwX1.hide_x).
        1: kwh_pre.
        1: intros DWH.
        1: do 3 (try kwh_step DWH).
        1: do 3 (try kwh_step DWH).
        1: do 3 (try kwh_step DWH).
        1: repeat kwh_step DWH.
        1: kwh_end DWH.
        1: (cbn [outside] in Hout; destruct Hout as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & _);
            unfold InflA_CallF.bodyXA; subst v;
            cbn [A_infwEntry.infw_cvA InflCtx6a.ca_sp InflCtx6a.ca_NF InflCtx6a.ca_CSP InflCtx6a.ca_S InflCtx6a.ca_ZP
                 InflCtx6a.ca_P0 InflCtx6a.ca_SCR];
            unfold InflCtx6a.IA_CSTK; fold FA; A_infwX1.hide_x).
        1: kwh_pre.
        1: intros DWH.
        1: do 3 (try kwh_step DWH).
        1: do 3 (try kwh_step DWH).
        1: do 3 (try kwh_step DWH).
        1: repeat kwh_step DWH.
        1: kwh_end DWH.
        1: (cbn [outside] in Hout; destruct Hout as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & _);
            unfold InflA_CallF.bodyXA; subst v;
            cbn [A_infwEntry.infw_cvA InflCtx6a.ca_sp InflCtx6a.ca_NF InflCtx6a.ca_CSP InflCtx6a.ca_S InflCtx6a.ca_ZP
                 InflCtx6a.ca_P0 InflCtx6a.ca_SCR];
            unfold InflCtx6a.IA_CSTK; fold FA; A_infwX1.hide_x).
        1: kwh_pre.
        1: intros DWH.
        1: do 3 (try kwh_step DWH).
        1: do 3 (try kwh_step DWH).
        1: do 3 (try kwh_step DWH).
        1: repeat kwh_step DWH.
        1: kwh_end DWH.
        1: (cbn [outside] in Hout; destruct Hout as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & _);
            unfold InflA_CallF.bodyXA; subst v;
            cbn [A_infwEntry.infw_cvA InflCtx6a.ca_sp InflCtx6a.ca_NF InflCtx6a.ca_CSP InflCtx6a.ca_S InflCtx6a.ca_ZP
                 InflCtx6a.ca_P0 InflCtx6a.ca_SCR];
            unfold InflCtx6a.IA_CSTK; fold FA; A_infwX1.hide_x).
        1: kwh_pre.
        1: intros DWH.
        1: do 3 (try kwh_step DWH).
        1: do 3 (try kwh_step DWH).
        1: do 3 (try kwh_step DWH).
        1: repeat kwh_step DWH.
        1: kwh_end DWH.
      + unfold WL, IO, IW in Hout.
        destruct (Z.ltb_spec 0 ocap); destruct (Z.ltb_spec 0 WN).
        1: (cbn [outside] in Hout; destruct Hout as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & _); lia).
        1: (cbn [outside] in Hout; destruct Hout as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & _); lia).
        1: (cbn [outside] in Hout; destruct Hout as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & _); lia).
        1: (cbn [outside] in Hout; destruct Hout as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & _); lia).
    - exact (ShadowKitA.wmono_grow AImg.asegs m' M' GR).
    - (* each range is a client range, or in the fake region or its shadow *)
      unfold WL, IO, IW.
      repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd].
      + left. left. left. split; lia.
      + left. right. right. left.
        assert (E8 : 8 * (shadow_of (FA - 16384) - AsanEmbed.ASHOFF) = FA - 16384) by (unfold AsanEmbed.ASHOFF; lia).
        rewrite E8. split; lia.
      + right. left. lia.
      + right. right. rewrite ESH, ESL. lia.
      + destruct BS as (b & Hb & B1 & B2). left. right. left. exists b. split; [exact Hb| lia].
      + destruct BP as (b & Hb & B1 & B2). left. right. left. exists b. split; [exact Hb| lia].
      + destruct (Z.ltb_spec 0 ocap) as [H|H]; cbn [fst snd].
        * destruct (BO H) as (b & Hb & B1 & B2). left. right. left. exists b. split; [exact Hb| lia].
        * left. left. left. split; lia.
      + destruct (Z.ltb_spec 0 WN) as [H|H]; cbn [fst snd].
        * destruct (BW H) as (b & Hb & B1 & B2). left. right. left. exists b. split; [exact Hb| lia].
        * left. left. left. split; lia.
    - intros a Ha. exact (HS a Ha).
    - intros c pos Hc Hp. exact (FS c pos Hc Hp). }
  exact HM.
Qed.
End XH0.
