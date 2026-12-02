(* AU port of the 11-15 text D17b/Both/D6A/SendTree6a_7.v (md5         ): module paths and names by the port rules;
   image literals by AddrAU name. Proof using pins: 10. *)
(*            (shared C5               , rules                ):                                 ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*        (seat of the Both/ layer): send_tree's walk on the both image, part 7 (the middle text), made by                          from the ASan text. What the both walk changes here: the cut points (f + 0x13c the loop head, f + 0x128 the latch, f + 0x1a4 the emit, f + 0x1e8 the repeat loop, f + 0xfd8 the next counts), the frame (192), and four sites that read a frame cell and so take the frame's record: the loop head (the tree's address, h_emitA / h_contA), the latch (max_code, latch_cA) and the equal-length case (S's alignment cell, big_eqA). The repeat loop's send hands the branch its own register set (RBREGSA; the names do not stand in this text). The contract TreesApiF6a.send_tree_run6aF is the lead tree's both one, unchanged. The other comments are the ASan text's. *)
(* unit-d            (ASan trees.c): send_tree on the dsl ASan image, part 7: the arms, the latch, the loop by levels
   (RefSendTree4's SL / OK), the walk and TreesApiF6a.send_tree_run6aF. U's D6U/SendTree6u_2 / _5 composition over the
   ASan sites. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 BitsLib TrSmallModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require RefSendTree3 RefSendTree4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require SendTree6a_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require SendTree6a_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require SendTree6a_3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require SendTree6a_4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require SendTree6a_5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require SendTree6a_6.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp : Z).
Variables (t : tree_id) (mc : Z) (RNG : footprint).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation T := (S + toff t).
Local Abbreviation SP := (sp - 192).
Local Abbreviation BRm := (BR6a F mem0 S p PBL).
Local Abbreviation L i := (Len ds t i).
Local Abbreviation BC c := (arr_get (ds_bl_tree_fc ds) c).
Local Abbreviation BL c := (arr_get (ds_bl_tree_dl ds) c).

Hypothesis HH : SendTree6a_1.STHa F mem0 mem S p PBL ds ra sp t mc RNG.

Let Hmc : 0 <= mc /\ mc + 1 < tsize t := SendTree6a_1.sta_mc _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hlen : forall i, 0 <= i <= mc -> 0 <= Len ds t i <= 15 := SendTree6a_1.sta_len _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hdl : forall i, 0 <= i < tsize t -> 0 <= arr_get (tree_dl ds t) i < 65536 :=
  SendTree6a_1.sta_dl _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HbL : forall c, 0 <= c < 19 -> 0 <= arr_get (ds_bl_tree_dl ds) c < 16 :=
  SendTree6a_1.sta_bl _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hsafe : RefSendTree4.send_tree_safe PBL ds t mc := SendTree6a_1.sta_safe _ _ _ _ _ _ _ _ _ _ _ _ HH.

Local Abbreviation PURE := (SendTree6a_1.PURE PBL ds).
Local Abbreviation GI := (SendTree6a_1.GI S p PBL).
Local Abbreviation GIF := (SendTree6a_1.GIF S p PBL sp).
Local Abbreviation CI := (SendTree6a_1.CI F mem0 S p PBL ds).
Local Abbreviation FRMS := (SendTree6a_1.FRMS S sp t mc).
Local Abbreviation HREGSA := (SendTree6a_1.HREGSA S sp).
Local Abbreviation DREGSA := (SendTree6a_1.DREGSA S sp).
Local Abbreviation RREGSA := (SendTree6a_1.RREGSA S sp).
Local Abbreviation GREGSA := (SendTree6a_1.GREGSA S sp).
Local Abbreviation JREGSA := (SendTree6a_1.JREGSA S sp).
Local Abbreviation CLOBI := SendTree6a_1.CLOBI.
Local Abbreviation CLOBP := SendTree6a_6.CLOBP.
Local Abbreviation cnts0 := (SendTree6a_6.cnts0 ds t).
Local Abbreviation cntsnz := SendTree6a_2.cntsnz.
Local Abbreviation PURE_Len := (SendTree6a_1.PURE_Len PBL ds t).
Local Abbreviation PURE_blc := (SendTree6a_1.PURE_blc PBL ds).
Local Abbreviation FRMS_keep := (SendTree6a_1.FRMS_keep F mem0 mem S p PBL ds ra sp t mc RNG HH).
Local Abbreviation h_emitA := (SendTree6a_2.h_emitA F mem0 mem S p PBL ds ra sp t mc RNG HH).
Local Abbreviation h_contA := (SendTree6a_2.h_contA F mem0 mem S p PBL ds ra sp t mc RNG HH).
Local Abbreviation latch_cA := (SendTree6a_2.latch_cA F mem0 mem S p PBL ds ra sp t mc RNG HH).
Local Abbreviation emit_casesA := (SendTree6a_2.emit_casesA F mem0 mem S p PBL ds ra sp t mc RNG HH).
Local Abbreviation emit_repA := (SendTree6a_2.emit_repA F mem0 mem S p PBL ds ra sp t mc RNG HH).
Local Abbreviation rep_brA := (SendTree6a_2.rep_brA F mem0 mem S p PBL ds ra sp t mc RNG HH).
Local Abbreviation tz_blkA := (SendTree6a_2.tz_blkA F mem0 mem S p PBL ds ra sp t mc RNG HH).
Local Abbreviation tnz_blkA := (SendTree6a_2.tnz_blkA F mem0 mem S p PBL ds ra sp t mc RNG HH).
Local Abbreviation rep_sendA := (SendTree6a_3.rep_sendA F mem0 mem S p PBL ds ra sp t mc RNG HH).
Local Abbreviation big_zA := (SendTree6a_3.big_zA F mem0 mem S p PBL ds ra sp t mc RNG HH).
Local Abbreviation big_eqA := (SendTree6a_3.big_eqA F mem0 mem S p PBL ds ra sp t mc RNG HH).
Local Abbreviation big_sendA := (SendTree6a_3.big_sendA F mem0 mem S p PBL ds ra sp t mc RNG HH).
Local Abbreviation r36aA := (SendTree6a_4.r36aA F mem0 mem S p PBL ds ra sp t mc RNG HH).
Local Abbreviation r36bA := (SendTree6a_4.r36bA F mem0 mem S p PBL ds ra sp t mc RNG HH).
Local Abbreviation z10aA := (SendTree6a_5.z10aA F mem0 mem S p PBL ds ra sp t mc RNG HH).
Local Abbreviation z138aA := (SendTree6a_5.z138aA F mem0 mem S p PBL ds ra sp t mc RNG HH).
Local Abbreviation z10bA := (SendTree6a_5.z10bA F mem0 mem S p PBL ds ra sp t mc RNG HH).
Local Abbreviation z138bA := (SendTree6a_5.z138bA F mem0 mem S p PBL ds ra sp t mc RNG HH).
Local Abbreviation pro_blkA := (SendTree6a_6.pro_blkA F mem0 mem S p PBL ds ra sp t mc RNG HH).
Local Abbreviation latch_xA := (SendTree6a_6.latch_xA F mem0 mem S p PBL ds ra sp t mc RNG HH).
Local Abbreviation PURE0 := (SendTree6a_6.PURE0 F mem0 mem S p PBL ds ra sp t mc RNG HH).
Local Notation SL := (RefSendTree4.SL t mc).
Local Notation OK := (RefSendTree4.OK PBL t mc).

Local Ltac frw H1 H2 := let r := fresh "r" in let Hr := fresh "Hr" in intros r Hr; rewrite (H2 r Hr); exact (H1 r Hr).

Lemma CI_PURE : forall m0 m s, CI m0 m s -> PURE s.
Proof using . intros m0 m s (_ & P & _). exact P. Qed.

Lemma L_facts : forall i, 0 <= i <= mc + 1 -> 0 <= L i < 65536 /\ (i <= mc -> L i <= 15).
Proof using Hdl Hlen Hmc.
  intros i Hi. pose proof Hmc as Hmc'. split.
  - unfold Len. apply Hdl. lia.
  - intros Hle. apply (proj2 (Hlen i ltac:(lia))).
Qed.

Lemma room_if1 : forall s (c : bool) v l,
  sbs_ok PBL s (if negb c then [(v, l)] else []) -> c = false -> sb_room PBL s l.
Proof using Hmc. intros s [|] v l H E; [discriminate|]. cbn in H. tauto. Qed.

Section Level.
Variables (m0 : word -> option byte) (regs0 : bvmap 5 word).
Hypothesis HAG0 : agree_out GIF mem m0.
Hypothesis HF0 : FRMS m0 regs0.
Hypothesis HRA : getr regs0 1 = ra.

(* the walk from pc to ra: the state ends as s', the saves come back from regs0's frame *)
Definition FIN (regs : bvmap 5 word) (pc : word) (m : word -> option byte) (s' : deflate_state) : Prop :=
  exists R m', mstepsF s6a_segs RNG (mkst regs pc m s6a_rom) (mkst R ra m' s6a_rom)
    /\ CI m0 m' s'
    /\ getr R 1 = ra /\ getr R 8 = getr regs0 8 /\ getr R 9 = getr regs0 9 /\ getr R 18 = getr regs0 18
    /\ getr R 19 = getr regs0 19 /\ getr R 20 = getr regs0 20 /\ getr R 21 = getr regs0 21
    /\ getr R 22 = getr regs0 22 /\ getr R 23 = getr regs0 23 /\ getr R 24 = getr regs0 24
    /\ getr R 25 = getr regs0 25 /\ getr R 26 = getr regs0 26 /\ getr R 27 = getr regs0 27
    /\ getr R 2 = zw sp
    /\ (forall r : reg, reg_in r CLOBP = false -> getr R r = getr regs r).

Lemma FIN_step : forall regs pc m R1 pc1 m1 s',
  mstepsF s6a_segs RNG (mkst regs pc m s6a_rom) (mkst R1 pc1 m1 s6a_rom) ->
  (forall r : reg, reg_in r CLOBI = false -> getr R1 r = getr regs r) ->
  FIN R1 pc1 m1 s' -> FIN regs pc m s'.
Proof using .
  intros regs pc m R1 pc1 m1 s' Hms1 Hfr1 (R2 & m2 & Hms2 & HC & E1 & E8 & E9 & E18 & E19 & E20 & E21 & E22 & E23 & E24
                                           & E25 & E26 & E27 & E2 & Hfr2).
  exists R2, m2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|]. split; [exact HC|].
  do 14 (split; [assumption|]).
  intros r Hr. rewrite (Hfr2 r Hr). apply Hfr1. eapply reg_in_sub; [| exact Hr]. reflexivity.
Qed.

(* the latch: out through the epilogue when n + 1 = mc + 1, else on to the loop head *)
Lemma latch : forall R m s' n pl' c' k' mx' mn',
  CI m0 m s' -> JREGSA R n pl' c' k' mx' mn' -> 0 <= n <= mc -> 0 <= c' < 65536 ->
  0 <= k' < 200 -> 0 <= mx' < 200 -> 0 <= mn' < 10 ->
  (forall R', HREGSA R' (n + 1) pl' c' k' mx' mn' -> n + 1 <= mc ->
     FIN R' ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_send_tree + 0x13c)) : word) m (SL s' (n + 1) pl' c' k' mx' mn')) ->
  FIN R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_send_tree + 0x128)) : word) m (SL s' (n + 1) pl' c' k' mx' mn').
Proof using HF0 HH HRA.
  intros R m s' n pl' c' k' mx' mn' HC HJ Hn Hc Hk Hmx Hmn HIH.
  pose proof HC as (_ & _ & HAG).
  pose proof (FRMS_keep m0 m regs0 HAG HF0) as HFm.
  destruct (Z.eq_dec (n + 1) (mc + 1)) as [En|En].
  - destruct (latch_xA R m regs0 n pl' c' k' mx' mn' HJ HFm HRA En Hc Hk Hmx Hmn)
      as (R3 & Hms3 & E1 & E8 & E9 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & E25 & E26 & E27 & E2 & Hfr3).
    rewrite RefSendTree4.SL_out by lia.
    exists R3, m. split; [exact Hms3|]. split; [exact HC|]. do 14 (split; [assumption|]). exact Hfr3.
  - destruct (latch_cA R m regs0 n pl' c' k' mx' mn' HJ HFm Hn En Hc Hk Hmx Hmn) as (R' & Hms & HRg & Hfr).
    eapply FIN_step; [exact Hms | exact Hfr|].
    apply HIH; [exact HRg | lia].
Qed.

(* the repeat loop: j sends of c *)
Lemma rep_loop : forall jn (j : Z) regs m s n c nl,
  j = Z.of_nat jn -> (1 <= jn)%nat -> j < 138 ->
  CI m0 m s -> RREGSA regs n c nl j -> 0 <= n <= mc -> 0 <= c <= 15 -> 0 <= nl < 65536 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.SendModel.sbs_ok PBL s (repeat (BC c, BL c) jn) ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_send_tree + 0x1e8)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_send_tree + 0xfd8)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI m0 m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.SendModel.sbs_run s (repeat (BC c, BL c) jn))
    /\ GREGSA R n c nl
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBI = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAG0 HH.
  induction jn as [|jn IH]; intros j regs m s n c nl Hj Hjn Hj138 HC HRr Hn Hc Hnl Hok; [lia|].
  cbn [repeat sbs_ok sbs_run] in Hok |- *. destruct Hok as (_ & Hroom & Hok).
  destruct (rep_sendA regs m0 m s n c nl j HC HAG0 HRr Hn Hc Hnl ltac:(lia) Hroom) as (R1 & m1 & Hms1 & HC1 & HR1 & Hfr1).
  destruct (rep_brA R1 m1 n c nl (j - 1) HR1 Hn Hc Hnl ltac:(lia)) as (R2 & Hms2 & HR2 & Hfr2).
  destruct jn as [|jn'].
  - replace (j - 1 =? 0) with true in Hms2, HR2 by (symmetry; apply Z.eqb_eq; lia).
    cbn [repeat sbs_run].
    exists R2, m1. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|]. split; [exact HC1|].
    split; [exact HR2 | frw Hfr1 Hfr2].
  - replace (j - 1 =? 0) with false in Hms2, HR2 by (symmetry; apply Z.eqb_neq; lia).
    destruct (IH (j - 1) R2 m1 _ n c nl ltac:(lia) ltac:(lia) ltac:(lia) HC1 HR2 Hn Hc Hnl Hok)
      as (R3 & m3 & Hms3 & HC3 & HR3 & Hfr3).
    exists R3, m3. split.
    { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2 | exact Hms3]. }
    split; [exact HC3|]. split; [exact HR3|].
    intros r Hr. rewrite (Hfr3 r Hr), (Hfr2 r Hr). exact (Hfr1 r Hr).
Qed.

(* one emit, from f + 0x1a4 to f + 0xfd8: the arms of st_calls *)
Lemma emit_arm : forall regs m s n pl c nl k mx mn,
  CI m0 m s -> DREGSA regs n pl c nl k mx mn -> 0 <= n <= mc -> 0 <= nl < 65536 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.RefSendTree4.BND pl c k mx mn ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.SendModel.sbs_ok PBL s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.SendModel.st_calls s mn c pl (k + 1)) ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_send_tree + 0x1a4)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_send_tree + 0xfd8)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI m0 m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.SendModel.sbs_run s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.SendModel.st_calls s mn c pl (k + 1)))
    /\ GREGSA R n c nl
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBI = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAG0 HF0 HH.
  intros regs m s n pl c nl k mx mn HC HD Hn Hnl HB Hok.
  pose proof HB as (Bpl & Bc & Bk & Bcn).
  assert (Bmx : mx <= 138 /\ (mn = 3 \/ mn = 4)) by (unfold RefSendTree4.cnts in Bcn;
    destruct (c =? 0); [injection Bcn; lia|]; destruct (c =? pl); injection Bcn; lia).
  pose proof HC as (_ & HPu & HAG).
  pose proof (FRMS_keep m0 m regs0 HAG HF0) as HFm.
  unfold st_calls in Hok |- *. rewrite !(PURE_blc s _ HPu) in Hok |- *.
  change REP_3_6 with 16 in *. change REPZ_3_10 with 17 in *. change REPZ_11_138 with 18 in *.
  destruct (Z.ltb_spec (k + 1) mn) as [Km|Km].
  - (* below mn: c, k + 1 times *)
    destruct (emit_repA regs m regs0 n pl c nl k mx mn HD HFm Hn Bc Hnl ltac:(lia) ltac:(lia) ltac:(lia) Km)
      as (R1 & Hms1 & HR1 & Hfr1).
    destruct (rep_loop (Z.to_nat (k + 1)) (k + 1) R1 m s n c nl ltac:(lia) ltac:(lia) ltac:(lia) HC HR1 Hn Bc Hnl Hok)
      as (R2 & m2 & Hms2 & HC2 & HG2 & Hfr2).
    exists R2, m2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HC2|]. split; [exact HG2 | frw Hfr1 Hfr2].
  - destruct (emit_casesA regs m n pl c nl k mx mn HD Hn Bc Hnl ltac:(lia) ltac:(lia) ltac:(lia) Km)
      as (R1 & Hms1 & HE1 & Hfr1).
    destruct (Z.eqb_spec c 0) as [Cz|Cz]; cbn [negb] in Hok |- *.
    + (* a run of zeros *)
      subst c. assert (Mn3 : mn = 3) by (unfold RefSendTree4.cnts in Bcn; cbn in Bcn; injection Bcn; lia).
      destruct (big_zA R1 m n pl nl k HE1 Hn Hnl ltac:(lia)) as (R2 & Hms2 & HZ2 & Hfr2).
      destruct (Z.leb_spec (k + 1) 10) as [K10|K10]; cbn [sbs_ok sbs_run] in Hok |- *.
      * destruct Hok as (_ & Hr1 & _ & Hr2 & _).
        destruct (z10aA R2 m0 m s regs0 n nl k HC HAG0 HF0 HZ2 Hn Hnl ltac:(lia) Hr1)
          as (R3 & m3 & Hms3 & HC3 & HZ3 & Hfr3).
        destruct (z10bA R3 m0 m3 _ regs0 n nl k HC3 HAG0 HF0 HZ3 Hn Hnl ltac:(lia) Hr2)
          as (R4 & m4 & Hms4 & HC4 & HG4 & Hfr4).
        exists R4, m4. split.
        { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|].
          eapply mstepsF_trans; [exact Hms3 | exact Hms4]. }
        split; [exact HC4|]. split; [exact HG4|].
        intros r Hr. rewrite (Hfr4 r Hr), (Hfr3 r Hr), (Hfr2 r Hr). exact (Hfr1 r Hr).
      * destruct Hok as (_ & Hr1 & _ & Hr2 & _).
        destruct (z138aA R2 m0 m s regs0 n nl k HC HAG0 HF0 HZ2 Hn Hnl ltac:(lia) Hr1)
          as (R3 & m3 & Hms3 & HC3 & HZ3 & Hfr3).
        destruct (z138bA R3 m0 m3 _ regs0 n nl k HC3 HAG0 HF0 HZ3 Hn Hnl ltac:(lia) Hr2)
          as (R4 & m4 & Hms4 & HC4 & HG4 & Hfr4).
        exists R4, m4. split.
        { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|].
          eapply mstepsF_trans; [exact Hms3 | exact Hms4]. }
        split; [exact HC4|]. split; [exact HG4|].
        intros r Hr. rewrite (Hfr4 r Hr), (Hfr3 r Hr), (Hfr2 r Hr). exact (Hfr1 r Hr).
    + destruct (Z.eqb_spec c pl) as [Cp|Cp]; cbn [negb app sbs_ok sbs_run] in Hok |- *.
      * (* c = pl: REP_3_6 with count k + 1 *)
        subst pl. assert (Mn : mx = 6 /\ mn = 3)
          by (unfold RefSendTree4.cnts in Bcn; replace (c =? 0) with false in Bcn by (symmetry; apply Z.eqb_neq; exact Cz);
              rewrite Z.eqb_refl in Bcn; injection Bcn; lia).
        destruct Hok as (_ & Hr1 & _ & Hr2 & _).
        destruct (big_eqA R1 m regs0 n c nl k HE1 HFm Hn ltac:(lia) Hnl ltac:(lia)) as (R2 & Hms2 & H62 & Hfr2).
        destruct (r36aA R2 m0 m s regs0 n c nl (k + 1) HC HAG0 HF0 H62 Hn ltac:(lia) Hnl ltac:(lia) Hr1)
          as (R3 & m3 & Hms3 & HC3 & H63 & Hfr3).
        destruct (r36bA R3 m0 m3 _ regs0 n c nl (k + 1) HC3 HAG0 HF0 H63 Hn ltac:(lia) Hnl ltac:(lia) Hr2)
          as (R4 & m4 & Hms4 & HC4 & HG4 & Hfr4).
        exists R4, m4. split.
        { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|].
          eapply mstepsF_trans; [exact Hms3 | exact Hms4]. }
        split; [exact HC4|]. split; [exact HG4|].
        intros r Hr. rewrite (Hfr4 r Hr), (Hfr3 r Hr), (Hfr2 r Hr). exact (Hfr1 r Hr).
      * (* c <> pl: c itself, then REP_3_6 with count k *)
        assert (Mn : mx = 7 /\ mn = 4)
          by (unfold RefSendTree4.cnts in Bcn; replace (c =? 0) with false in Bcn by (symmetry; apply Z.eqb_neq; exact Cz);
              replace (c =? pl) with false in Bcn by (symmetry; apply Z.eqb_neq; exact Cp); injection Bcn; lia).
        destruct Hok as (_ & Hr0 & _ & Hr1 & _ & Hr2 & _).
        replace (k + 1 - 1) with k in * by lia.
        destruct (big_sendA R1 m0 m s regs0 n pl c nl k HC HAG0 HF0 HE1 Hn ltac:(lia) Cp Bpl Hnl ltac:(lia) Hr0)
          as (R2 & m2 & Hms2 & HC2 & H62 & Hfr2).
        destruct (r36aA R2 m0 m2 _ regs0 n c nl k HC2 HAG0 HF0 H62 Hn ltac:(lia) Hnl ltac:(lia) Hr1)
          as (R3 & m3 & Hms3 & HC3 & H63 & Hfr3).
        destruct (r36bA R3 m0 m3 _ regs0 n c nl k HC3 HAG0 HF0 H63 Hn ltac:(lia) Hnl ltac:(lia) Hr2)
          as (R4 & m4 & Hms4 & HC4 & HG4 & Hfr4).
        exists R4, m4. split.
        { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|].
          eapply mstepsF_trans; [exact Hms3 | exact Hms4]. }
        split; [exact HC4|]. split; [exact HG4|].
        intros r Hr. rewrite (Hfr4 r Hr), (Hfr3 r Hr), (Hfr2 r Hr). exact (Hfr1 r Hr).
Qed.

(* the loop by levels (U's level) *)
Lemma level : forall f n, 0 <= n -> mc + 1 - n <= Z.of_nat f ->
  forall regs m s pl c k mx mn,
    CI m0 m s -> HREGSA regs n pl c k mx mn -> n <= mc -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.RefSendTree4.BND pl c k mx mn -> c = L n ->
    OK s n pl c k mx mn -> FIN regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_send_tree + 0x13c)) : word) m (SL s n pl c k mx mn).
Proof using HAG0 HF0 HRA Hdl Hlen Hmc.
  induction f as [|f IH]; intros n Hn0 Hf regs m s pl c k mx mn HC HRg Hn HB Ec Hok; [exfalso; lia|].
  pose proof Hmc as Hmc'.
  pose proof HB as (Bpl & Bc & Bk & Bcn).
  assert (Bmx : mx <= 138 /\ (mn = 3 \/ mn = 4)) by (unfold RefSendTree4.cnts in Bcn;
    destruct (c =? 0); [injection Bcn; lia|]; destruct (c =? pl); injection Bcn; lia).
  pose proof (L_facts (n + 1) ltac:(lia)) as [R1 R1'].
  pose proof (RefSendTree4.OK_step PBL t mc s n pl c k mx mn ltac:(lia) Hok) as Hok'. cbv zeta in Hok'.
  rewrite RefSendTree4.SL_step by lia. cbv zeta.
  rewrite (PURE_Len s (n + 1) (CI_PURE _ _ _ HC)) in Hok' |- *.
  set (nl := L (n + 1)) in *.
  assert (IHn : forall R' m' s' pl' c' k' mx' mn',
            CI m0 m' s' -> HREGSA R' (n + 1) pl' c' k' mx' mn' -> n + 1 <= mc -> RefSendTree4.BND pl' c' k' mx' mn' ->
            c' = nl -> OK s' (n + 1) pl' c' k' mx' mn' ->
            FIN R' ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_send_tree + 0x13c)) : word) m' (SL s' (n + 1) pl' c' k' mx' mn')).
  { intros. apply (IH (n + 1)); try assumption; lia. }
  destruct (Sumbool.sumbool_of_bool ((k + 1 <? mx) && (c =? nl))) as [CC|CC]; rewrite CC in Hok' |- *.
  - (* the run goes on *)
    apply andb_prop in CC. destruct CC as [C1 C2]. apply Z.ltb_lt in C1. apply Z.eqb_eq in C2.
    pose proof HC as (_ & _ & HAG).
    pose proof (FRMS_keep m0 m regs0 HAG HF0) as HFm.
    destruct (h_contA regs m0 m s regs0 n pl c k mx mn HC HAG0 HFm HRg ltac:(lia) Bc Bk ltac:(lia) ltac:(lia) C1 C2)
      as (R & Hms & HJ & Hfr).
    eapply FIN_step; [exact Hms | exact Hfr|].
    rewrite <- C2. apply (latch R m s n pl c (k + 1) mx mn HC HJ); [lia | lia | lia | lia | lia |].
    intros R' HRg' Hle. apply (IHn R' m s pl c (k + 1) mx mn HC HRg' Hle); [| exact C2 | rewrite C2; exact Hok'].
    unfold RefSendTree4.BND. repeat split; try lia. exact Bcn.
  - (* an emit *)
    assert (Hcase : mx <= k + 1 \/ c <> nl).
    { apply Bool.andb_false_iff in CC. destruct CC as [C1|C1]; [apply Z.ltb_ge in C1; lia | apply Z.eqb_neq in C1; lia]. }
    pose proof HC as (_ & _ & HAG).
    pose proof (FRMS_keep m0 m regs0 HAG HF0) as HFm.
    destruct (h_emitA regs m0 m s regs0 n pl c k mx mn HC HAG0 HFm HRg ltac:(lia) Bc Bk ltac:(lia) ltac:(lia) Hcase)
      as (Rd & Hmsd & HD & Hfrd).
    eapply FIN_step; [exact Hmsd | exact Hfrd|].
    rewrite RefSendTree4.cnts_tree_counts in Hok' |- *.
    assert (Hok1 : sbs_ok PBL s (st_calls s mn c pl (k + 1))).
    { clear -Hok'. unfold RefSendTree4.cnts in Hok'. destruct (nl =? 0); [exact (proj1 Hok')|].
      destruct (nl =? c); exact (proj1 Hok'). }
    destruct (emit_arm Rd m s n pl c nl k mx mn HC HD ltac:(lia) ltac:(lia) HB Hok1) as (Ra & ma & Hmsa & HCa & HGa & Hfra).
    eapply FIN_step; [exact Hmsa | exact Hfra|].
    set (s' := sbs_run s _) in *.
    unfold RefSendTree4.cnts in Hok' |- *.
    pose proof HCa as (_ & _ & HAGa).
    destruct (Z.eqb_spec nl 0) as [E1|E1].
    + (* nl = 0: (138, 3) *)
      cbn beta iota zeta in Hok'. destruct Hok' as [_ Hok2].
      rewrite E1 in HGa, Hok2 |- *.
      destruct (tz_blkA Ra ma n c HGa ltac:(lia) Bc) as (Rt & Hmst & HJt & Hfrt).
      eapply FIN_step; [exact Hmst | exact Hfrt|].
      apply (latch Rt ma s' n c 0 0 138 3 HCa HJt); [lia | lia | lia | lia | lia |].
      intros R' HRt Hle. apply (IHn R' ma s' c 0 0 138 3 HCa HRt Hle); [| symmetry; exact E1 | exact Hok2].
      unfold RefSendTree4.BND, RefSendTree4.cnts. cbn. repeat split; lia.
    + destruct (tnz_blkA Ra ma n c nl HGa ltac:(lia) Bc ltac:(lia)) as (Rt & Hmst & HJt & Hfrt).
      eapply FIN_step; [exact Hmst | exact Hfrt|].
      unfold SendTree6a_2.cntsnz in HJt. rewrite (Z.eqb_sym c nl) in HJt.
      replace (nl =? 0) with false in Hok' by (symmetry; apply Z.eqb_neq; exact E1).
      destruct (Z.eqb_spec nl c) as [E2|E2]; cbn [fst snd] in HJt; cbn beta iota zeta in Hok'; destruct Hok' as [_ Hok2].
      * apply (latch Rt ma s' n c nl 0 6 3 HCa HJt); [lia | lia | lia | lia | lia |].
        intros R' HRt Hle. apply (IHn R' ma s' c nl 0 6 3 HCa HRt Hle); [| reflexivity | exact Hok2].
        unfold RefSendTree4.BND, RefSendTree4.cnts. replace (nl =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
        rewrite E2, Z.eqb_refl. repeat split; lia.
      * apply (latch Rt ma s' n c nl 0 7 4 HCa HJt); [lia | lia | lia | lia | lia |].
        intros R' HRt Hle. apply (IHn R' ma s' c nl 0 7 4 HCa HRt Hle); [| reflexivity | exact Hok2].
        unfold RefSendTree4.BND, RefSendTree4.cnts. replace (nl =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
        replace (nl =? c) with false by (symmetry; apply Z.eqb_neq; lia). repeat split; lia.
Qed.

End Level.

Lemma send_tree_SL : send_tree ds t mc = SL ds 0 (-1) (L 0) 0 (fst cnts0) (snd cnts0).
Proof using .
  unfold send_tree, RefSendTree4.SL, SendTree6a_6.cnts0. cbv zeta. replace (mc + 1 - 0) with (mc + 1) by lia.
  destruct (L 0 =? 0); reflexivity.
Qed.

(* ---- the walk: prologue, the loop by levels (out through the latch's exit and the epilogue) ---- *)
Theorem send_tree_runA : forall regs,
  getr regs 10 = zw S -> getr regs 11 = zw T -> getr regs 12 = zw mc -> getr regs 2 = zw sp -> getr regs 1 = ra ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_send_tree) : word) mem s6a_rom) (mkst R ra m' s6a_rom)
    /\ BRm m' (send_tree ds t mc)
    /\ getr R 2 = getr regs 2
    /\ (forall r : reg, reg_in r ST_CLOB6a = false -> getr R r = getr regs r).
Proof using Hdl Hlen Hmc Hsafe.
  intros regs P10 P11 P12 P2 P1.
  pose proof Hmc as Hmc'.
  destruct (pro_blkA regs P10 P11 P12 P2) as (R1 & m1 & Hms1 & HC1 & HAG1 & HF1 & HH1 & Hfr1).
  pose proof (L_facts 0 ltac:(lia)) as [R0 R0']. specialize (R0' ltac:(lia)).
  assert (HB0 : RefSendTree4.BND (-1) (L 0) 0 (fst cnts0) (snd cnts0)).
  { unfold RefSendTree4.BND, RefSendTree4.cnts, SendTree6a_6.cnts0. destruct (Z.eqb_spec (L 0) 0); cbn [fst snd];
      [repeat split; lia|].
    replace (L 0 =? -1) with false by (symmetry; apply Z.eqb_neq; lia). repeat split; lia. }
  assert (Hok0 : OK ds 0 (-1) (L 0) 0 (fst cnts0) (snd cnts0)).
  { pose proof Hsafe as Hs. unfold RefSendTree4.send_tree_safe in Hs. unfold SendTree6a_6.cnts0.
    unfold RefSendTree3.cnts0 in Hs. exact Hs. }
  destruct (level m1 regs HAG1 HF1 P1 (Datatypes.S (Z.to_nat (mc + 1))) 0 ltac:(lia) ltac:(lia) R1 m1 ds (-1) (L 0) 0
              (fst cnts0) (snd cnts0) HC1 HH1 ltac:(lia) HB0 eq_refl Hok0)
    as (R2 & m2 & Hms2 & HC2 & E1 & E8 & E9 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & E25 & E26 & E27 & E2 & Hfr2).
  rewrite <- send_tree_SL in HC2.
  pose proof HC2 as (HB2 & _ & _).
  exists R2, m2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
  split; [exact HB2|].
  split; [rewrite E2, P2; reflexivity|].
  apply (frame_fix R2 regs 1%bv); [rewrite E1, P1; reflexivity|].
  apply (frame_fix R2 regs 2%bv); [rewrite E2, P2; reflexivity|].
  apply (frame_fix R2 regs 8%bv); [exact E8|]. apply (frame_fix R2 regs 9%bv); [exact E9|].
  apply (frame_fix R2 regs 18%bv); [exact E18|]. apply (frame_fix R2 regs 19%bv); [exact E19|].
  apply (frame_fix R2 regs 20%bv); [exact E20|]. apply (frame_fix R2 regs 21%bv); [exact E21|].
  apply (frame_fix R2 regs 22%bv); [exact E22|]. apply (frame_fix R2 regs 23%bv); [exact E23|].
  apply (frame_fix R2 regs 24%bv); [exact E24|]. apply (frame_fix R2 regs 25%bv); [exact E25|].
  apply (frame_fix R2 regs 26%bv); [exact E26|]. apply (frame_fix R2 regs 27%bv); [exact E27|].
  intros r Hr. rewrite (Hfr2 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  apply Hfr1. eapply reg_in_sub; [|exact Hr]; reflexivity.
Qed.

End Walk.

Theorem send_tree_run6aF_ok : TreesApiF6a.send_tree_run6aF.
Proof.
  unfold TreesApiF6a.send_tree_run6aF.
  intros RNG F mem0 mem S p PBL ds ra sp t mc regs Hret HLb HCF HB Ht Hmc Hlen Hdl HbC HbL Hbinv HPBL HUB Hsafe
    HSB HSS HSP HAS HAP HSPH HSP47 P10 P11 P12 P2 P1 HRI HRF HRS HRSs HRP HRPs.
  assert (HH : SendTree6a_1.STHa F mem0 mem S p PBL ds ra sp t mc RNG) by (constructor; assumption).
  unfold A6A_SEND_TREE.
  replace (zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_send_tree) with ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_send_tree) : word) by (apply bv_eq; reflexivity).
  exact (send_tree_runA F mem0 mem S p PBL ds ra sp t mc RNG HH regs P10 P11 P12 P2 P1).
Qed.

End FXG.
