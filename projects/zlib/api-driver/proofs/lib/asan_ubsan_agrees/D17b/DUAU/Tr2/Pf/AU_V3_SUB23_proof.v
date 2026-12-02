(*                      (                  ,            's        assignment; api r2          ASAN+UBSAN, pin                     ,
   lps         ): the PROOF of row AU_V3_SUB23 = AVStmts.V_check_stmtA 3 ("last", entry AVStmts.A_V_LAST = target_run+0x24a8) and
   4 ("live", entry AVStmts.A_V_LIVE = target_run+0x24c0) (statement                       de02e71d). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_V3_SUB23_proof.
   Route: the 11-15 arms (UBSan D17b/DP/Sp/P_fr_vchk.v V_last_proof / V_live_proof; ASan D17b/DUA/Sp/A_fr_V1A.v C_lastA / C_liveA)
   in the r2 AU form of              's AU_V2_SUB0 proof:
   - the machine walks: my D17b/DUAU/Tr2/Pf/AU_V3_SUB23_wF (AU_tr_V3 +0x24a8, AU_tr_V3w +0x26e8, AU_tr_V3CMP +0x3350, AU_tr_V4
     +0x24c0, AU_tr_V4k +0x2708, AU_tr_V4w +0x2714, AU_tr_V4loop +0x2f34, AU_tr_V4cmp +0x2f5c, AU_tr_V4CMP +0x3390) and
                  's D17b/DUAU/Tr2/Pf/AU_V2_SUB0_wF (AU_tr_VSJ +0x2554, au_pf_str); each operand byte is read by a CALL of
     dsl_u8, over the placed AU site                          (a Section hypothesis named as the site says), in one lemma
     u8_callA (the call, the invariant after it by vpc_closeA with window 16);
   - the VM frame pieces: D17b/DUAU/Tr2/Sp/AVfr_lib (             ): vrd_factsA, vpc_closeA, T_noteA (the lines; WAY = the
     compare site, the short line's j, or the fail tail itself), vpost_earlierA, implMDA_bind_assocV;
   - the model's reads pointwise by the placed DUA ArmKitM2A KM.dsl_u8_eval / KM.u8f_in (image-free; the AU model has the same
     D-state and PStateA): no function equality;
   - the live count: the machine's loop value AU_V3_SUB23_wF.live_cnt against the model's filter (live_cnt_relA,     copy).
   Section hypotheses: AVfr_lib's (LR_FRAME, LR_VM: the 11-15 A_fr_V0A.v l.140-147 librep laws; LAWS: the placed
                         record; vnote_siteA_r2: the AU note site) and the placed site dsl_u8_specA_r2. Nothing else.
   Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.Sp Require ArmKitM2A.   (* FIRST: the ASan kit by its full name only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Strings.String Strings.Ascii.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame ITree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Cells InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AFake_iface AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ASpFrame ASpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import ASpPure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ASpPres A_minvA ASpKit ASpClose.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA DslPrimD DslRunD DslRunDFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DslZlibDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import SpineStmtA ArmStmtA ASpFrags.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require AVStmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require note_siteA_r2 vnote_siteA_r2 AsanLawsA_r2 dsl_u8_specA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_V2_SUB0_wF AU_V3_SUB23_wF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require AVfr_lib.   (* LAST: the shared VM-frame pieces *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
#[local] Abbreviation MDA B := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj B).
Module PL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.
Module PF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_fmts.
Module PLN := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_lines.
Module NS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.
Module IA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.
Module IK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.
Module KM := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.Sp.ArmKitM2A.
Module VW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_V2_SUB0_wF.
Module W3 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_V3_SUB23_wF.
Module AF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AVfr_lib.
Module ZA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.
Module AB := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.

(* ------------------------------------------------------------------ *)
(** ** image-free helpers (RULING    ; 11-15 sources by line) *)
(* ------------------------------------------------------------------ *)
(** 11-15 P_fr_note.v:82 *)
Lemma udigits_aux_length : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
(** 11-15 P_fr_note.v:87 *)
Lemma udecZ_length : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_length 23 (v / 10)). lia.
Qed.
(** 11-15 P_fr_note.v:93 *)
Lemma sdecZ_length : forall v, (1 <= length (sdecZ v) <= 25)%nat.
Proof. intros v. unfold sdecZ. pose proof (udecZ_length (- v)). pose proof (udecZ_length v). destruct (v <? 0); cbn [length]; lia. Qed.

(** 11-15 D17b/DU/Sp/U_fr_lib.v zbyte_at_to_bytes (r2 DU U_fr_lib l.221;    ) *)
Lemma zbyte_at_to_bytesL : forall prog i, Forall (fun b => 0 <= b < 256) prog -> 0 <= i ->
  zbyte_at (to_bytes prog) i = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.znth prog i.
Proof.
  intros prog i FB Hi. unfold zbyte_at, to_bytes, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.znth. rewrite nth_error_map.
  destruct (Z.ltb_spec i 0); [lia|].
  destruct (nth_error prog (Z.to_nat i)) as [b|] eqn:E; cbn.
  - rewrite (nth_error_nth _ _ _ E). pose proof (proj1 (Forall_forall _ _) FB _ (nth_error_In _ _ E)) as R. cbn in R.
    apply unsigned_lit8. exact R.
  - apply nth_error_None in E. rewrite nth_overflow by lia. reflexivity.
Qed.

(** 11-15 P_vop_lib.v:147 (   , as               's UBSan live_cnt_rel, over the AU VmRepA.hs_rel): the machine's count over
    V's cell record (AU_V3_SUB23_wF.live_cnt) vs the model's filter over [d_h] *)
Lemma live_cnt_relA : forall (hp : option DslZlib.zobj -> Z -> Prop) kind (dh : list (handle DslZlib.zobj)) (mh : list (Z * Z * Z)),
  hs_rel hp dh mh ->
  Z.of_N (DslBytes.lengthN (filter (fun e => negb (h_kind e =? 0) && ((kind =? 0) || kind_matches_u (h_kind e) kind)) dh))
  = W3.live_cnt kind mh.
Proof.
  intros hp kind dh. unfold kind_matches_u, DslBytes.m32, DslBytes.ones32.
  induction dh as [|e dh IH]; intros [|[[kd p] n] mh] R; cbn [hs_rel] in R; try contradiction.
  - reflexivity.
  - destruct R as [[Ek [_ [_ En]]] R']. subst kd. cbn [W3.live_cnt]. unfold W3.live_hit.
    destruct (negb (h_kind e =? 0) && ((kind =? 0) || (Z.land (h_kind e) 4294967295 =? kind))) eqn:EB.
    + rewrite list_basics.list.filter_cons_True by (rewrite EB; exact I). cbn [DslBytes.lengthN]. rewrite N2Z.inj_succ, (IH mh R'). lia.
    + rewrite list_basics.list.filter_cons_False by (rewrite EB; exact id). rewrite (IH mh R'). lia.
Qed.

(** 11-15 P_fr_vchk.v:644 *)
Lemma ZN_eqb : forall (a : Z) (g : N), 0 <= a -> (Z.to_N a =? g)%N = (a =? Z.of_N g).
Proof.
  intros a g Ha. destruct (Z.eqb_spec a (Z.of_N g)) as [E|NE].
  - apply N.eqb_eq. lia.
  - apply N.eqb_neq. lia.
Qed.

(** the lines call no float conversion, whatever the values (11-15 A_fr_V1A.v l.99-106, l.183-194) *)
Lemma fpc_lastV3 : forall (a b : Z) (str : list Z),
  PL.fp_calls (length PF.FMT_expect_last) PF.FMT_expect_last [PL.PA_u a; PL.PA_i b; PL.PA_s str] = [].
Proof. intros a b str. vm_compute. reflexivity. Qed.
Lemma fpc_last_unknownV3 : forall a : Z,
  PL.fp_calls (length PF.FMT_expect_last_unknown) PF.FMT_expect_last_unknown [PL.PA_u a] = [].
Proof. intros a. vm_compute. reflexivity. Qed.
Lemma fpc_liveV3 : forall (a b c : Z) (str : list Z),
  PL.fp_calls (length PF.FMT_expect_live) PF.FMT_expect_live [PL.PA_u a; PL.PA_u b; PL.PA_u c; PL.PA_s str] = [].
Proof. intros a b c str. vm_compute. reflexivity. Qed.
Lemma fpc_live_rangeV3 : forall a : Z,
  PL.fp_calls (length PF.FMT_expect_live_range) PF.FMT_expect_live_range [PL.PA_u a] = [].
Proof. intros a. vm_compute. reflexivity. Qed.

(** the pass / FAIL argument of a want/got line: its slot holds .str.7 / .str.8 (AU_V2_SUB0_wF.au_pf_str) *)
Lemma pf_staticV3 : forall ok : bool,
  NS.strs_hasA (bv_unsigned (Z_to_bv 64 (VW.au_pf_str ok))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.pass_fail ok) = true.
Proof. intros [|]; vm_compute; reflexivity. Qed.

(** a middle run of a cell list, at its byte offset *)
Lemma rw_cells_mid : forall segs m A pre mid post k, Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size pre) = k ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells segs m A (pre ++ mid ++ post) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells segs m (A + k) mid.
Proof.
  intros segs m A pre mid post k Ek [[Hwf Hb] Hw].
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_wf_app in Hwf. destruct Hwf as [H1 H23].
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_wf_app in H23. destruct H23 as [H2 _].
  rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_bytes_app in Hb.
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_app in Hb. destruct Hb as [_ Hb].
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_app in Hb. destruct Hb as [Hb _].
  rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_bytes_length pre H1), Ek in Hb.
  rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size_app in Hw.
  split; [split; [exact H2| exact Hb]|].
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.InitMem.wr_at_sub; [exact Hw| lia| lia].
Qed.

(** the stack top above the run's initial sp (ABase.al_top = page_round_up_Z (al_sp0 - 0xa0)) *)
Lemma al_top_geA : forall L, AB.al_sp0 L - 160 <= AB.al_top L.
Proof. intros L. unfold AB.al_top, page_round_up_Z, page_size. Z.div_mod_to_equations. lia. Qed.

(** the slot ta_vh (s1 + 456 = V + 192 = &V.h[0]) as one cell, from the spine-private cells and the slot context *)
Lemma slot_vhA : forall (F : actxA) (SPE : Z) (sl : trslotsA) (sv : svregs) (m : mem),
  sprivA F SPE sl sv m -> slots_ctxA F sl ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (ac_s1 F + 456)
    [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (V_A F + 192))].
Proof.
  intros F SPE sl sv m SPR CTX.
  assert (EVH : ta_vh sl = V_A F + 192)
    by (clear - CTX; unfold slots_ctxA in CTX; cbv zeta in CTX;
        repeat match goal with H : _ /\ _ |- _ => destruct H end; assumption).
  destruct SPR as (SC & _). destruct SC as (_ & _ & _ & R4).
  pose proof (rw_cells_mid psegs m (ac_s1 F + A_SLOT_RUN4)
                (wcells [ta_dlen223 sl; ta_line sl; ta_fmt3 sl; ta_shoff sl; ta_varena sl; ta_scw sl; ta_scd sl; ta_sco sl;
                         ta_rep sl; ta_sci sl; ta_vp80 sl])
                (wcells [ta_vh sl]) (wcells [ta_fnvp sl; ta_fnvb sl]) 88 eq_refl R4) as R.
  replace (ac_s1 F + A_SLOT_RUN4 + 88) with (ac_s1 F + 456) in R by (unfold A_SLOT_RUN4; lia).
  rewrite EVH in R. exact R.
Qed.

(* ------------------------------------------------------------------ *)
(** ** the D-level helpers over the AU ImplA (the ASan A_Vchk_lib's implMDA_bind_evalA / implMDA_pure_bindV,    , over the
    AU ImplA, whose implMDA is the same text) *)
(* ------------------------------------------------------------------ *)
Section PureAU.
  Context {rc : runConstT}.
  Lemma implMDA_bind_evalAU : forall {A B} RNG (m0 : MDA A) (k : A -> MDA B) (d : DS) (a : A) (d' : DS) st Q ms,
    m0 d st = Monad.mret (a, d') st -> IA.implMDA RNG (k a d') st Q ms ->
    IA.implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD m0 k d) st Q ms.
  Proof.
    intros A B RNG m0 k d a d' st Q ms E H.
    unfold IA.implMDA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD, Monad.mbind in *. rewrite E.
    cbn [Monad.mret ebind fst snd]. exact H.
  Qed.
  Lemma implMDA_pure_bindAU : forall {A B} RNG (f : DS -> A * DS) (k : A -> MDA B) (d : DS) s Q ms,
    IA.implMDA RNG (k (fst (f d)) (snd (f d))) s Q ms ->
    IA.implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.pureD f) k d) s Q ms.
  Proof.
    intros A B RNG f k d s Q ms H.
    eapply (implMDA_bind_evalAU RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.pureD f) k d (fst (f d)) (snd (f d)) s); [| exact H].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.pureD, Monad.mret. destruct (f d) as [a d']. reflexivity.
  Qed.
End PureAU.

Section ProofAU3.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MDA Z.
  Variable zkill_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> MDA unit.
  Variable zkill_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> MDA unit.
  Variable zser_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> list Z.
  Variable zser_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  (** the exit path's cells: a Variable of V_check_stmtA, unused by these arms *)
  Variable exit_kitA : mem -> Prop.
  #[local] Abbreviation MINV := (MemInvA librep hp AI glob_shzA).
  #[local] Abbreviation PRES F SPE := (presFA AI F (winFA F SPE)).
  #[local] Abbreviation VPOST := (AVStmts.vpostA librep hp AI glob_shzA).
  (* AVfr_lib's Section hypotheses, word for word *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a)
       /\ (wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None -> wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  Hypothesis vnote_siteA_r2 :
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.vnote_siteA_r2.vnote_siteA_r2_stmt librep hp AI glob_shzA.
  (* the placed AU site of dsl_u8 (         ; proof          ), named as the site says *)
  Hypothesis dsl_u8_specA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u8_specA_r2.dsl_u8_specA_r2_stmt.

  Local Notation vrd_factsAU := (AF.vrd_factsA librep hp AI glob_shzA).
  Local Notation vpc_closeAU := (AF.vpc_closeA librep hp AI glob_shzA LR_FRAME LR_VM LAWS).
  Local Notation T_noteAU := (AF.T_noteA librep hp AI glob_shzA LR_FRAME LR_VM LAWS vnote_siteA_r2).
  Local Notation vpost_earlierAU := (AF.vpost_earlierA librep hp AI glob_shzA).

  (** an empty stacked-word list at [ac_sp F] (T_noteA's bytes_at premise, as AVfr_lib.T_shortA proves it) *)
  Local Ltac bys0 ALS ALO AAB AB47 :=
    cbn [u64s]; split; [clear - ALS ALO; pose proof (@ATOP_lo rc); unfold ARM_STACK_A in *; lia|];
    split; [cbn [length Z.of_nat]; clear - AAB AB47; lia|]; intros i Hi; cbn in Hi; clear - Hi; lia.

  (* ------------------------------------------------------------------ *)
  (** ** u8_callA: a dsl_u8 call from target_run (a0 = V, ra = [RT]), over the AU site, at a state where a byte is left
      ([d_pc d < d_fe d]): back at [RT] with a0 = the byte [w], x1 / a1 .. a5 arbitrary, and the invariant at the advanced
      D-state (vpc_closeA, window 16 = dsl_u8's frame) *)
  (* ------------------------------------------------------------------ *)
  Lemma u8_callA : forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem)
      (sl : trslotsA) (sv : svregs) (RT w : Z) (Q : machine_state -> Prop)
      (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okA F K SPE -> fpA F RNG -> MINV F RNG d st m -> sprivA F SPE sl sv m ->
    d_pc d < d_fe d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.znth (d_prog d) (d_pc d) = w ->
    0 <= RT < 2^64 -> RT mod 2 = 0 ->
    (forall (m' : mem) (y1 y11 y12 y13 y14 y15 : word),
       MINV F RNG (sd_pc d (d_pc d + 1)) st m' -> sprivA F SPE sl sv m' -> PRES F SPE m m' ->
       ExecF.evtF psegs RNG Q
         (MS (lregsA F SPE y1 x5 x6 x7 (wz w) y11 y12 y13 y14 y15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31)
             FR (wz RT) fc None m' (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q
      (MS (lregsA F SPE (wz RT) x5 x6 x7 (wz (V_A F)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31)
          FR (wz AddrAU.f_dsl_u8) fc None m (seg_rom psegs)).
  Proof.
    intros F K SPE RNG d st m sl sv RT w Q x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 FR fc
      SP FP MI SPR LT EW RTR RTE KC.
    afrag_openA librep hp AI glob_shzA F SPE SP FP MI.
    assert (MC : MemInvAc librep hp AI glob_shzA F RNG d st m c)
      by (apply (proj2 (MemInvAc_iff librep hp AI glob_shzA F RNG d st m c)); exists LA, LBL, errv; exact MO).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog _ WF) as FB.
    assert (PLP : 0 < zlength (d_prog d)) by (clear - CUR LT; unfold Prelim.zlength in *; lia).
    pose proof (vrd_factsAU F K SPE RNG d st m c SP FP MC PLP)
      as (_ & PRE & PB & SHB0 & SZV & SZP & RVA & RPA & _ & PL0 & PLO & RPG & RPS & _).
    assert (UV : U_u8.u8_val c (to_bytes (d_prog d)) = w).
    { rewrite <- EW. unfold U_u8.u8_val. rewrite E3, E5.
      replace (d_pc d <? d_fe d) with true by (symmetry; apply Z.ltb_lt; exact LT).
      apply zbyte_at_to_bytesL; [exact FB| clear - CUR; lia]. }
    assert (UP : U_u8.u8_pc c = d_pc d + 1).
    { unfold U_u8.u8_pc. rewrite E3, E5. replace (d_pc d <? d_fe d) with true by (symmetry; apply Z.ltb_lt; exact LT).
      reflexivity. }
    eapply ExecF.evtF_cut.
    { unfold lregsA.
      apply (dsl_u8_specA_r2 RNG (ac_sp F) (V_A F) c (to_bytes (d_prog d)) (ac_lo F) m FR fc);
        [ exact V | exact PB | exact MEMI | exact PRE | exact STK
        | clear - ALS; unfold ARM_STACK_A in *; lia
        | clear - ALO; lia
        | right; clear - VF ALS; unfold VSIZE, ARM_STACK_A in *; lia
        | exact PLO | exact PL0 | exact SHB0 | exact SZV | exact SZP | exact RVA | exact RPA | exact VIM
        | eapply ExecF.rng_sub'; [exact FP1| clear - TOP; lia]
        | exact FP3 | exact FP6 | exact FP7 | exact RPG | exact RPS ]. }
    intros ms2 (y1 & y11 & y12 & y13 & y14 & y15 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2 & ST2 & SHB2 & SZV2 & SZP2).
    rewrite UP in V2. rewrite UV.
    pose proof (vpc_closeAU F K SPE RNG d st m m2 sl sv c LA LBL errv (d_pc d + 1) 16 SP MO SPR
                  ltac:(clear - LT CUR; lia) ltac:(lia) V2 MU2 WM2 MI2 ST2) as (MI3 & SPR3 & PR3).
    rewrite (ret_pc_even RT RTR RTE).
    exact (KC m2 y1 y11 y12 y13 y14 y15 MI3 SPR3 PR3).
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** sub 3, "expect last": short | want = dsl_u8; want > 3 -> the unknown line (ra = the fail tail); else got =
      V.last_rc, the want/got line (ra + 0x3350), the compare (11-15 P_fr_vchk.v:214 V_last_proof, A_fr_V1A.v C_lastA) *)
  (* ------------------------------------------------------------------ *)
  Theorem AU_V3_last_proof :
    AVStmts.V_check_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 3.
  Proof.
    unfold AVStmts.V_check_stmtA.
    intros F K SPE RNG d st m sl sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x22 x25 x28 x29 x30 x31 FR fc
      SP FP MI SPR SINV DC DI ROOM FRM XK SM2 SM1 PC1 SUB.
    destruct ROOM as (RM1 & RM2 & RM3).
    change (AVStmts.A_V_ENTRY 3) with AVStmts.A_V_LAST.
    pose proof MI as MI0.
    afrag_openA librep hp AI glob_shzA F SPE SP FP MI.
    assert (MC : MemInvAc librep hp AI glob_shzA F RNG d st m c)
      by (apply (proj2 (MemInvAc_iff librep hp AI glob_shzA F RNG d st m c)); exists LA, LBL, errv; exact MO).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog _ WF) as FB. pose proof (vw_last_rc _ WF) as LRC.
    assert (VB : V_A F + VSIZE <= 2^64) by (clear - VF ALS AAB AB47; unfold V_A, A_V_OFF, VSIZE, ARM_STACK_A in *; lia).
    (* the model: vop_checkD's last branch *)
    unfold vop_checkD, fr_avail. apply AF.implMDA_bind_assocV. apply implMDA_pure_bindAU. cbv beta zeta. cbn [fst snd].
    unfold DSL_VOP_DIGEST, DSL_VOP_COUNT, DSL_VOP_LAST. cbn [Z.eqb Pos.eqb]. cbv iota.
    destruct (Z.eq_dec (d_fe d) (d_pc d)) as [EQ|NE].
    - (* short: the "expect last short FAIL" line *)
      replace ((1 <=? Z.to_N (d_fe d - d_pc d))%N) with false by (symmetry; apply N.leb_gt; clear - EQ; lia).
      cbn [negb]. cbv iota.
      apply ZA.implMDA_prefix.
      apply (W3.AU_tr_V3 RNG _ F SPE c m FR fc x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz 16) x22 x25 x28 x29 x30 x31);
        [ exact VIM | exact VB | exact V | exact WFC | exact FP6 | | ].
      2:{ intros NE'. exfalso. rewrite E3, E5 in NE'. exact (NE' EQ). }
      intros _. apply ExecF.evtF_done. cbv beta.
      unfold lregsA.
      eapply (T_noteAU F K SPE RNG d st m sl sv c PF.FMT_expect_last_short _ [] W3.AU_FMT_LAST_SHORT (ac_sp F)
                VW.AU_TR_VSJ [] false x5 x6 x7 x12 x13 x14 x15 x16 x17 x18 x19 (wz 16) x22 x25 x28 x29 x30 x31 FR fc);
        [ exact SP | exact FP | exact MC | exact SPR | exact SINV | exact FRM
        | clear; unfold ARM_STACK_A, NS.NOTE_STACK_A; lia
        | unfold zlength; cbn [length]; lia
        | clear - A32; Z.div_mod_to_equations; lia
        | bys0 ALS ALO AAB AB47
        | vm_compute; reflexivity
        | exact I
        | apply PLN.line_expect_last_short
        | vm_compute; reflexivity
        | unfold zlength; rewrite length_app; cbn [length DslBytes.s String.length Ascii.N_of_ascii]; lia
        | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
        | clear - RM2; lia
        | clear - RM1; lia
        | apply ret_pc_even; clear; unfold VW.AU_TR_VSJ; cbn; lia
        | ].
      (* the way: + 0x2554 j the fail tail *)
      intros RNG' m' FR' fc' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Q' FP' SPR' HQ.
      apply VW.AU_tr_VSJ. apply ExecF.evtF_done.
      exact (HQ (wz VW.AU_TR_VSJ) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 (wz 16) x22 x25 t3 t4 t5 t6).
    - (* the want byte: dsl_u8 by call *)
      assert (LT : d_pc d < d_fe d) by (clear - NE CUR; lia).
      replace ((1 <=? Z.to_N (d_fe d - d_pc d))%N) with true by (symmetry; apply N.leb_le; clear - LT; lia).
      cbn [negb]. cbv iota.
      apply AF.implMDA_bind_assocV.
      eapply (implMDA_bind_evalAU RNG _ _ d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.znth (d_prog d) (d_pc d))
                (sd_pc d (d_pc d + 1)) st);
        [ rewrite KM.dsl_u8_eval, (KM.u8f_in d LT); reflexivity | ].
      cbv beta.
      apply AF.implMDA_bind_assocV. apply ZA.implMDA_getD. cbv beta zeta.
      remember (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.znth (d_prog d) (d_pc d)) as want eqn:EW.
      pose proof (znth_range (d_prog d) (d_pc d) FB) as WR. rewrite <- EW in WR.
      unfold DSL_NONE.
      apply ZA.implMDA_prefix.
      apply (W3.AU_tr_V3 RNG _ F SPE c m FR fc x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz 16) x22 x25 x28 x29 x30 x31);
        [ exact VIM | exact VB | exact V | exact WFC | exact FP6
        | intros EQ'; exfalso; rewrite E3, E5 in EQ'; clear - EQ' LT; lia | ].
      intros _.
      apply (u8_callA F K SPE RNG d st m sl sv W3.AU_TR_V3U8 want _ x5 x6 x7 (wz (mv_frame_end c)) x12 x13 x14 x15 x16 x17 x18 x19
               (wz 16) x22 x25 x28 x29 x30 x31 FR fc SP FP MI0 SPR LT (eq_sym EW));
        [ clear; unfold W3.AU_TR_V3U8; cbn; lia | clear; unfold W3.AU_TR_V3U8; cbn; lia | ].
      intros m2 y1 y11 y12 y13 y14 y15 MI2 SPR2 PR2.
      (* V's record after the read *)
      pose proof MI2 as (c2 & MC2). pose proof MC2 as MC2'. apply MemInvAc_iff in MC2'. destruct MC2' as (LA2 & LBL2 & errv2 & MO2).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKit.minv_wfcA librep hp AI glob_shzA _ _ _ _ _ c2 LA2 LBL2 errv2 AOK MO2)
        as WFC2.
      pose proof MO2 as (V2 & REL2 & _).
      pose proof REL2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E17 & _).
      assert (LRC2 : 0 <= mv_last_rc c2 <= 3) by (rewrite E17; exact LRC).
      replace (d_last_rc (sd_pc d (d_pc d + 1))) with (mv_last_rc c2) by (rewrite E17; reflexivity).
      apply (W3.AU_tr_V3w RNG _ F SPE want c2 m2 FR fc y1 x5 x6 x7 y11 y12 y13 y14 y15 x16 x17 x18 x19 (wz 16) x22 x25
               x28 x29 x30 x31);
        [ exact WR | exact VIM | exact VB | exact V2 | exact WFC2 | exact FP6 | | ].
      + (* want >= 4: the unknown line, ra = the fail tail *)
        intros GE4. apply ExecF.evtF_done. cbv beta.
        replace (3 <? want) with true by (symmetry; apply Z.ltb_lt; clear - GE4; lia). cbv iota.
        unfold lregsA.
        eapply IK.implMDA_mono.
        { eapply (T_noteAU F K SPE RNG (sd_pc d (d_pc d + 1)) st m2 sl sv c2 PF.FMT_expect_last_unknown _ [PL.PA_u want]
                    W3.AU_FMT_LAST_UNKNOWN (ac_sp F) AVStmts.A_V_TFAIL [] false
                    x5 x6 x7 (wz want) y13 y14 y15 x16 x17 (wz want) x19 (wz 16) x22 x25 x28 x29 x30 x31 FR fc);
            [ exact SP | exact FP | exact MC2 | exact SPR2 | exact SINV | exact FRM
            | clear; unfold ARM_STACK_A, NS.NOTE_STACK_A; lia
            | unfold zlength; cbn [length]; lia
            | clear - A32; Z.div_mod_to_equations; lia
            | bys0 ALS ALO AAB AB47
            | vm_compute; reflexivity
            | cbn [NS.args_staticA NS.arg_staticA app]; rewrite unsigned_lit by (clear - WR; lia);
              split; [split; [clear - WR; lia| apply Z.mod_small; clear - WR; lia]| exact I]
            | apply PLN.line_expect_last_unknown; clear - WR; lia
            | apply fpc_last_unknownV3
            | unfold zlength; rewrite !length_app; pose proof (udecZ_length want);
              cbn [length DslBytes.s String.length Ascii.N_of_ascii]; lia
            | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
            | cbn [d_out_bytes sd_pc]; clear - RM2; lia
            | cbn [d_n_fail sd_pc]; clear - RM1; lia
            | apply ret_pc_even; clear; unfold AVStmts.A_V_TFAIL; cbn; lia
            | ].
          intros RNG' m' FR' fc' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Q' FP' SPR' HQ.
          apply ExecF.evtF_done.
          exact (HQ (wz AVStmts.A_V_TFAIL) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz want) x19 (wz 16) x22 x25 t3 t4 t5 t6). }
        intros r s' RNG' ms' PO. eapply vpost_earlierAU; [exact PR2| exact PO].
      + (* want < 4: got = V.last_rc, the want/got line (ra + 0x3350), the compare *)
        intros LT4. apply ExecF.evtF_done. cbv beta.
        replace (3 <? want) with false by (symmetry; apply Z.ltb_ge; clear - LT4; lia). cbv iota zeta.
        unfold lregsA.
        eapply IK.implMDA_mono.
        { eapply (T_noteAU F K SPE RNG (sd_pc d (d_pc d + 1)) st m2 sl sv c2 PF.FMT_expect_last _
                    [PL.PA_u want; PL.PA_i (mv_last_rc c2);
                     PL.PA_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.pass_fail (want =? mv_last_rc c2))]
                    W3.AU_FMT_LAST (ac_sp F) W3.AU_TR_V3CMP [] (want =? mv_last_rc c2)
                    x5 x6 x7 (wz want) (wz (mv_last_rc c2)) (wz (VW.au_pf_str (want =? mv_last_rc c2))) y15 x16 x17
                    (wz want) (wz (mv_last_rc c2)) (wz 16) x22 x25 x28 x29 x30 x31 FR fc);
            [ exact SP | exact FP | exact MC2 | exact SPR2 | exact SINV | exact FRM
            | clear; unfold ARM_STACK_A, NS.NOTE_STACK_A; lia
            | unfold zlength; cbn [length]; lia
            | clear - A32; Z.div_mod_to_equations; lia
            | bys0 ALS ALO AAB AB47
            | vm_compute; reflexivity
            | cbn [NS.args_staticA NS.arg_staticA app];
              split; [split; [clear - WR; lia| rewrite unsigned_lit by (clear - WR; lia); apply Z.mod_small; clear - WR; lia]|];
              split; [split; [clear - LRC2; lia| rewrite unsigned_lit by (clear - LRC2; lia); reflexivity]|];
              split; [apply pf_staticV3| exact I]
            | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.pass_fail;
              apply PLN.line_expect_last; [clear - WR; lia| clear - LRC2; lia]
            | apply fpc_lastV3
            | unfold zlength; rewrite !length_app; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.pass_fail;
              pose proof (udecZ_length want); pose proof (sdecZ_length (mv_last_rc c2));
              destruct (want =? mv_last_rc c2); cbn [length DslBytes.s String.length Ascii.N_of_ascii]; lia
            | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.pass_fail; destruct (want =? mv_last_rc c2);
              repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_sdecZ
                           | apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
            | cbn [d_out_bytes sd_pc]; clear - RM2; lia
            | cbn [d_n_fail sd_pc]; clear - RM1; lia
            | apply ret_pc_even; clear; unfold W3.AU_TR_V3CMP; cbn; lia
            | ].
          (* the compare site + 0x3350: s2 = want, s3 = got *)
          intros RNG' m' FR' fc' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Q' FP' SPR' HQ.
          apply (W3.AU_tr_V3CMP RNG' Q' F SPE want (mv_last_rc c2) m' FR' fc' (wz W3.AU_TR_V3CMP) t0 t1 t2
                   a0 a1 a2 a3 a4 a5 a6 a7 (wz 16) x22 x25 t3 t4 t5 t6); [clear - WR; lia| clear - LRC2; lia|].
          apply ExecF.evtF_done.
          exact (HQ (wz W3.AU_TR_V3CMP) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz want) (wz (mv_last_rc c2)) (wz 16) x22 x25
                    t3 t4 t5 t6). }
        intros r s' RNG' ms' PO. eapply vpost_earlierAU; [exact PR2| exact PO].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** sub 4, "expect live": short | kind, want = dsl_u8 x2; kind > 64 -> the range line (ra = the fail tail); else
      got = the live count over V.h (the loop), the kind/want/got line (ra + 0x3390), the compare (11-15 P_fr_vchk.v:651
      V_live_proof, A_fr_V1A.v C_liveA) *)
  (* ------------------------------------------------------------------ *)
  Theorem AU_V3_live_proof :
    AVStmts.V_check_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 4.
  Proof.
    unfold AVStmts.V_check_stmtA.
    intros F K SPE RNG d st m sl sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x22 x25 x28 x29 x30 x31 FR fc
      SP FP MI SPR SINV DC DI ROOM FRM XK SM2 SM1 PC1 SUB.
    destruct ROOM as (RM1 & RM2 & RM3).
    change (AVStmts.A_V_ENTRY 4) with AVStmts.A_V_LIVE.
    pose proof MI as MI0.
    afrag_openA librep hp AI glob_shzA F SPE SP FP MI.
    assert (MC : MemInvAc librep hp AI glob_shzA F RNG d st m c)
      by (apply (proj2 (MemInvAc_iff librep hp AI glob_shzA F RNG d st m c)); exists LA, LBL, errv; exact MO).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog _ WF) as FB.
    assert (VB : V_A F + VSIZE <= 2^64) by (clear - VF ALS AAB AB47; unfold V_A, A_V_OFF, VSIZE, ARM_STACK_A in *; lia).
    (* the model: vop_checkD's live branch *)
    unfold vop_checkD, fr_avail. apply AF.implMDA_bind_assocV. apply implMDA_pure_bindAU. cbv beta zeta. cbn [fst snd].
    unfold DSL_VOP_DIGEST, DSL_VOP_COUNT, DSL_VOP_LAST, DSL_VOP_LIVE. cbn [Z.eqb Pos.eqb]. cbv iota.
    destruct (Z.le_gt_cases (d_fe d - d_pc d) 1) as [LE1|GT1].
    - (* short: the "expect live short FAIL" line *)
      replace ((2 <=? Z.to_N (d_fe d - d_pc d))%N) with false by (symmetry; apply N.leb_gt; clear - LE1 CUR; lia).
      cbn [negb]. cbv iota.
      apply ZA.implMDA_prefix.
      apply (W3.AU_tr_V4 RNG _ F SPE c m FR fc x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz 16) x22 x25 x28 x29 x30 x31);
        [ exact VIM | exact VB | exact V | exact WFC | rewrite E3, E5; clear - CUR; lia | exact FP6 | | ].
      2:{ intros GE. exfalso. rewrite E3, E5 in GE. clear - GE LE1. lia. }
      intros _. apply ExecF.evtF_done. cbv beta.
      unfold lregsA.
      eapply (T_noteAU F K SPE RNG d st m sl sv c PF.FMT_expect_live_short _ [] W3.AU_FMT_LIVE_SHORT (ac_sp F)
                VW.AU_TR_VSJ [] false x5 x6 x7 x12 x13 x14 x15 x16 x17 x18 x19 (wz 16) x22 x25 x28 x29 x30 x31 FR fc);
        [ exact SP | exact FP | exact MC | exact SPR | exact SINV | exact FRM
        | clear; unfold ARM_STACK_A, NS.NOTE_STACK_A; lia
        | unfold zlength; cbn [length]; lia
        | clear - A32; Z.div_mod_to_equations; lia
        | bys0 ALS ALO AAB AB47
        | vm_compute; reflexivity
        | exact I
        | apply PLN.line_expect_live_short
        | vm_compute; reflexivity
        | unfold zlength; rewrite length_app; cbn [length DslBytes.s String.length Ascii.N_of_ascii]; lia
        | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
        | clear - RM2; lia
        | clear - RM1; lia
        | apply ret_pc_even; clear; unfold VW.AU_TR_VSJ; cbn; lia
        | ].
      intros RNG' m' FR' fc' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Q' FP' SPR' HQ.
      apply VW.AU_tr_VSJ. apply ExecF.evtF_done.
      exact (HQ (wz VW.AU_TR_VSJ) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 (wz 16) x22 x25 t3 t4 t5 t6).
    - (* kind, want: dsl_u8 by call, twice *)
      assert (LT : d_pc d < d_fe d) by (clear - GT1; lia).
      assert (LT2 : d_pc d + 1 < d_fe d) by (clear - GT1; lia).
      replace ((2 <=? Z.to_N (d_fe d - d_pc d))%N) with true by (symmetry; apply N.leb_le; clear - GT1 CUR; lia).
      cbn [negb]. cbv iota.
      apply AF.implMDA_bind_assocV.
      eapply (implMDA_bind_evalAU RNG _ _ d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.znth (d_prog d) (d_pc d))
                (sd_pc d (d_pc d + 1)) st);
        [ rewrite KM.dsl_u8_eval, (KM.u8f_in d LT); reflexivity | ].
      cbv beta.
      apply AF.implMDA_bind_assocV.
      eapply (implMDA_bind_evalAU RNG _ _ (sd_pc d (d_pc d + 1))
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.znth (d_prog d) (d_pc d + 1))
                (sd_pc (sd_pc d (d_pc d + 1)) (d_pc (sd_pc d (d_pc d + 1)) + 1)) st);
        [ rewrite KM.dsl_u8_eval, (KM.u8f_in (sd_pc d (d_pc d + 1)) ltac:(cbn [d_pc d_fe sd_pc]; clear - LT2; lia));
          reflexivity | ].
      cbv beta.
      apply AF.implMDA_bind_assocV. apply ZA.implMDA_getD. cbv beta zeta.
      lazymatch goal with |- context [DSL_KIND_MAX ?L] => replace (DSL_KIND_MAX L) with 64 by reflexivity end.
      remember (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.znth (d_prog d) (d_pc d)) as kind eqn:EK.
      remember (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.znth (d_prog d) (d_pc d + 1)) as want eqn:EW.
      pose proof (znth_range (d_prog d) (d_pc d) FB) as KR. rewrite <- EK in KR.
      pose proof (znth_range (d_prog d) (d_pc d + 1) FB) as WR. rewrite <- EW in WR.
      pose proof (udecZ_length kind) as LN0.
      apply ZA.implMDA_prefix.
      apply (W3.AU_tr_V4 RNG _ F SPE c m FR fc x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz 16) x22 x25 x28 x29 x30 x31);
        [ exact VIM | exact VB | exact V | exact WFC | rewrite E3, E5; clear - CUR; lia | exact FP6
        | intros LTs; exfalso; rewrite E3, E5 in LTs; clear - LTs GT1; lia | ].
      intros _.
      (* the first read: kind (ra + 0x2708) *)
      apply (u8_callA F K SPE RNG d st m sl sv W3.AU_TR_V4U8A kind _ x5 x6 x7 (wz (mv_frame_end c - mv_pc c)) x12 x13 x14 x15
               x16 x17 x18 x19 (wz 16) x22 x25 x28 x29 x30 x31 FR fc SP FP MI0 SPR LT (eq_sym EK));
        [ clear; unfold W3.AU_TR_V4U8A; cbn; lia | clear; unfold W3.AU_TR_V4U8A; cbn; lia | ].
      intros m2 y1 y11 y12 y13 y14 y15 MI2 SPR2 PR2.
      (* + 0x2708: s2 = kind ; a0 = V ; jal dsl_u8 (ra + 0x2714) *)
      apply (W3.AU_tr_V4k RNG _ F SPE m2 FR fc y1 x5 x6 x7 (wz kind) y11 y12 y13 y14 y15 x16 x17 x18 x19 (wz 16) x22 x25
               x28 x29 x30 x31).
      (* the second read: want *)
      apply (u8_callA F K SPE RNG (sd_pc d (d_pc d + 1)) st m2 sl sv W3.AU_TR_V4U8B want _ x5 x6 x7 y11 y12 y13 y14 y15
               x16 x17 (wz kind) x19 (wz 16) x22 x25 x28 x29 x30 x31 FR fc SP FP MI2 SPR2
               ltac:(cbn [d_pc d_fe sd_pc]; clear - LT2; lia) ltac:(rewrite EW; reflexivity));
        [ clear; unfold W3.AU_TR_V4U8B; cbn; lia | clear; unfold W3.AU_TR_V4U8B; cbn; lia | ].
      intros m3 z1 z11 z12 z13 z14 z15 MI3 SPR3 PR3.
      (* V's record after the reads *)
      pose proof MI3 as (c3 & MC3). pose proof MC3 as MC3'. apply MemInvAc_iff in MC3'. destruct MC3' as (LA3 & LBL3 & errv3 & MO3).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKit.minv_wfcA librep hp AI glob_shzA _ _ _ _ _ c3 LA3 LBL3 errv3 AOK MO3)
        as WFC3.
      pose proof MO3 as (V3 & REL3 & _).
      pose proof REL3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HS3 & _).
      (* the slot ta_vh at m3, its footprint *)
      pose proof (slot_vhA F SPE sl sv m3 SPR3 (proj1 SINV)) as SLOT3.
      assert (RS : ExecF.rng RNG (ac_s1 F + 456) 8).
      { eapply ExecF.rng_sub'; [exact FP1|]. pose proof (al_top_geA (ac_L F)) as ATG.
        clear - ATG ES1 ESP TS SP0 ALS. unfold ARM_STACK_A in *. lia. }
      apply (W3.AU_tr_V4w RNG _ F SPE kind want m3 FR fc z1 x5 x6 x7 z11 z12 z13 z14 z15 x16 x17 x19 (wz 16) x22 x25
               x28 x29 x30 x31);
        [ exact KR | exact WR
        | clear - ES1 ALS ALO AL; unfold ARM_STACK_A in *; lia
        | clear - ES1 AAB AB47; lia
        | clear - VF; unfold V_A, A_V_OFF in *; lia
        | exact VB | exact SLOT3 | exact RS | | ].
      + (* kind > 64: the range line, ra = the fail tail *)
        intros KG. apply ExecF.evtF_done. cbv beta.
        replace (64 <? kind) with true by (symmetry; apply Z.ltb_lt; clear - KG; lia). cbv iota.
        unfold lregsA.
        eapply IK.implMDA_mono.
        { eapply (T_noteAU F K SPE RNG _ st m3 sl sv c3 PF.FMT_expect_live_range _ [PL.PA_u kind]
                    W3.AU_FMT_LIVE_RANGE (ac_sp F) AVStmts.A_V_TFAIL [] false
                    x5 x6 x7 (wz kind) z13 z14 z15 x16 x17 (wz kind) (wz want) (wz 16) x22 x25 x28 x29 x30 x31 FR fc);
            [ exact SP | exact FP | exact MC3 | exact SPR3 | exact SINV | exact FRM
            | clear; unfold ARM_STACK_A, NS.NOTE_STACK_A; lia
            | unfold zlength; cbn [length]; lia
            | clear - A32; Z.div_mod_to_equations; lia
            | bys0 ALS ALO AAB AB47
            | vm_compute; reflexivity
            | cbn [NS.args_staticA NS.arg_staticA app]; rewrite unsigned_lit by (clear - KR; lia);
              split; [split; [clear - KR; lia| apply Z.mod_small; clear - KR; lia]| exact I]
            | apply PLN.line_expect_live_range; clear - KR; lia
            | apply fpc_live_rangeV3
            | unfold zlength; rewrite !length_app; cbn [length DslBytes.s String.length Ascii.N_of_ascii]; clear - LN0; lia
            | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
            | cbn [d_out_bytes sd_pc]; clear - RM2; lia
            | cbn [d_n_fail sd_pc]; clear - RM1; lia
            | apply ret_pc_even; clear; unfold AVStmts.A_V_TFAIL; cbn; lia
            | ].
          intros RNG' m' FR' fc' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Q' FP' SPR' HQ.
          apply ExecF.evtF_done.
          exact (HQ (wz AVStmts.A_V_TFAIL) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz kind) (wz want) (wz 16) x22 x25 t3 t4 t5 t6). }
        intros r s' RNG' ms' PO. eapply vpost_earlierAU; [exact PR2|]. eapply vpost_earlierAU; [exact PR3| exact PO].
      + (* kind <= 64: the count loop over V.h, the line (ra + 0x3390), the compare *)
        intros K64.
        apply (W3.AU_tr_V4loop (mv_h c3) [] RNG _ F SPE (V_A F + 192) kind 0 m3 FR fc z1 x5 x6 x7 z11 z12 z13 z14 z15 x16 x17
                 (wz want) x22 x25 x28 x29 x30 x31);
          [ clear - VF; unfold V_A, A_V_OFF in *; lia
          | exact VB | exact FP6
          | cbn [length Z.of_nat]; lia
          | exact (proj1 (proj2 (proj1 (VAT_hsplit psegs m3 (V_A F) c3 (wf_h_len _ WFC3)) V3)))
          | cbn [length]; rewrite (wf_h_len _ WFC3); reflexivity
          | intros E0; pose proof (wf_h_len _ WFC3) as L0; rewrite E0 in L0; discriminate L0
          | eapply Forall_impl; [| exact (wf_h _ WFC3)]; intros [[k p] n] (Hk & _); exact Hk
          | exact KR
          | cbn [length Z.of_nat]; lia
          | ].
        intros u11 u12 u13.
        rewrite Z.add_0_l.
        pose proof (live_cnt_relA hp kind _ (mv_h c3) HS3) as GOTE.
        pose proof (W3.live_cnt_range kind (mv_h c3)) as GRr. rewrite (wf_h_len _ WFC3) in GRr.
        change (Z.of_nat NHANDLES) with 16 in GRr.
        rewrite <- GOTE. rewrite <- GOTE in GRr.
        match type of GOTE with Z.of_N ?g = _ => set (got := g) in * end.
        apply (W3.AU_tr_V4cmp RNG _ F SPE kind want (Z.of_N got) m3 FR fc z1 x5 x6 x7 (wz (V_A F + 576)) u11 u12 u13 z14 z15
                 x16 x17 x22 x25 x28 x29 x30 x31); [clear - WR; lia| clear - GRr; lia|].
        apply ExecF.evtF_done. cbv beta.
        replace (64 <? kind) with false by (symmetry; apply Z.ltb_ge; clear - K64; lia). cbv iota.
        rewrite (ZN_eqb want got) by (clear - WR; lia).
        unfold lregsA.
        eapply IK.implMDA_mono.
        { eapply (T_noteAU F K SPE RNG _ st m3 sl sv c3 PF.FMT_expect_live _
                    [PL.PA_u kind; PL.PA_u want; PL.PA_u (Z.of_N got);
                     PL.PA_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.pass_fail (want =? Z.of_N got))]
                    W3.AU_FMT_LIVE (ac_sp F) W3.AU_TR_V4CMP [] (want =? Z.of_N got)
                    x5 x6 x7 (wz kind) (wz want) (wz (Z.of_N got)) (wz (VW.au_pf_str (want =? Z.of_N got))) x16 x17
                    (wz kind) (wz want) (wz (Z.of_N got)) x22 x25 x28 x29 x30 x31 FR fc);
            [ exact SP | exact FP | exact MC3 | exact SPR3 | exact SINV | exact FRM
            | clear; unfold ARM_STACK_A, NS.NOTE_STACK_A; lia
            | unfold zlength; cbn [length]; lia
            | clear - A32; Z.div_mod_to_equations; lia
            | bys0 ALS ALO AAB AB47
            | vm_compute; reflexivity
            | cbn [NS.args_staticA NS.arg_staticA app];
              split; [split; [clear - KR; lia| rewrite unsigned_lit by (clear - KR; lia); apply Z.mod_small; clear - KR; lia]|];
              split; [split; [clear - WR; lia| rewrite unsigned_lit by (clear - WR; lia); apply Z.mod_small; clear - WR; lia]|];
              split; [split; [clear - GRr; lia| rewrite unsigned_lit by (clear - GRr; lia); apply Z.mod_small; clear - GRr; lia]|];
              split; [apply pf_staticV3| exact I]
            | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.pass_fail;
              apply PLN.line_expect_live; clear - KR WR GRr; lia
            | apply fpc_liveV3
            | unfold zlength; rewrite !length_app; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.pass_fail, udecN;
              pose proof (udecZ_length want); pose proof (udecZ_length (Z.of_N got));
              destruct (want =? Z.of_N got); cbn [length DslBytes.s String.length Ascii.N_of_ascii]; lia
            | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.pass_fail; destruct (want =? Z.of_N got);
              repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_udecN
                           | apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
            | cbn [d_out_bytes sd_pc]; clear - RM2; lia
            | cbn [d_n_fail sd_pc]; clear - RM1; lia
            | apply ret_pc_even; clear; unfold W3.AU_TR_V4CMP; cbn; lia
            | ].
          (* the compare site + 0x3390: s3 = want, s4 = got *)
          intros RNG' m' FR' fc' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Q' FP' SPR' HQ.
          apply (W3.AU_tr_V4CMP RNG' Q' F SPE want (Z.of_N got) m' FR' fc' (wz W3.AU_TR_V4CMP) t0 t1 t2
                   a0 a1 a2 a3 a4 a5 a6 a7 (wz kind) x22 x25 t3 t4 t5 t6); [clear - WR; lia| clear - GRr; lia|].
          apply ExecF.evtF_done.
          exact (HQ (wz W3.AU_TR_V4CMP) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz kind) (wz want) (wz (Z.of_N got)) x22 x25
                    t3 t4 t5 t6). }
        intros r s' RNG' ms' PO. eapply vpost_earlierAU; [exact PR2|]. eapply vpost_earlierAU; [exact PR3| exact PO].
  Qed.
End ProofAU3.
