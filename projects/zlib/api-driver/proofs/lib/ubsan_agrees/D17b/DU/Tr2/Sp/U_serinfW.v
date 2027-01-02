(*                      (                          ;                     ): the MACHINE WALK of the r2 UBSan dsl_serialize on the
   K_INF path (kind 4), for SerKindsU.ser_inf_U (             's header). Tree path D17b/DU/Tr2/Sp/U_serinfW.v.
   r2 UBSan code (symbol + offset;           dis/dsl_serialize_u.dis): a 48-byte frame, saves ra s0 s1 s2 at +40 +32 +24 +16;
     dsl_serialize+0x0 .. +0x38   prologue, dispatch (kind - 1 <u 2 no, kind = 3 no, kind = 4 yes)
     dsl_serialize+0x3c           sw zero,8(sp) (dict_len) ; the tag 'I' at sp+4 by dsl_ser_bytes(S, sp+4, 1) ; ser_u32 n
     dsl_serialize+0x64 .. +0x6c  the UBSan null / alignment checks on p (trap at +0x304, not taken)
     dsl_serialize+0x70 .. +0xe8  total_in @16, total_out @40, adler @96 (ld, two ser_u32), data_type @88 (lw, sra 31), msg @48
     dsl_serialize+0xec .. +0x10c inflateMark(p): two ser_u32 (lo, sra 32)
     dsl_serialize+0x110 .. +0x148 inflateGetDictionary(p, ser_win, sp+8); rc = 0 and len <= 32768: ser_u32 len, then
                                  dsl_ser_bytes(S, ser_win, len) at +0x2cc; otherwise ser_u32(-1) at +0x2dc
     dsl_serialize+0x2e8 .. +0x300 rc 0, the epilogue.
   The zlib calls are premises in the      contract form: ZiStmtDU.zi_mark / zi_getdict of the one record zi_libDU.
   Route: 11-15 D17b/DU/Sp/H_serki1.v ki_s1 (the head) and D17b/DU/Sp/H_serkinfB.v kinf_tail (the tail, without the
   inflateCodesUsed / inflateSyncPoint calls r2 dropped); the r2 plain twin                                  pki_s1 /
   P_serkinfB.v pkinf_tail / P_serkinf.v p_dsl_ser_kinf_spec (48-byte frame, same order of fields).
       copies (source named at each): the walk kit of H_serkdK.v l.40-84 (xkd, maccd, u32d, w32d, i64fd, u64fd) and of
   H_serkinfB.v l.64-317 (ro_cells_xport, msg_fold, rpres_of_munch_k, ser_i64_long, xk, macck, u32r, pra, xr, m32, u32g,
   i64long, zpre_k, zpre_g, kinf_X, kinf_post); H_sergz.v l.78 (zx32_lo), l.240 (rw_cells_C1_at), l.292 (u64_words');
   U_serraw.v l.85 (to_bytes_unsigned_sr). Those 11-15 files are not built in       (their other parts read 11-15 addresses). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require Import DslBytes.   (* first: its [byte] (= Z) must not shadow BvBase.byte *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslState DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require InflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZApiMisc.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec Require ZSerPub.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr InitMem SysStep RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZiStmtDU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpVm. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import H_fold. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import H_serbytes. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import H_seru32. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import H_serstr. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import H_serkit. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import U_zmisc. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import U_zmsgstr.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

Definition SERWIN : Z := AddrU.d_ser_win.
Definition KIU_ENTRY : Z := AddrU.f_dsl_serialize.

(* ===================================================================== *)
(** **     copies: small lemmas                                          *)
(* ===================================================================== *)
(** 11-15 D17b/DU/Sp/U_serraw.v l.85 (A26.to_bytes_unsigned, restated) *)
Lemma to_bytes_unsigned_kiu : forall l, Forall (fun b => 0 <= b < 256) l -> map bv_unsigned (to_bytes l) = l.
Proof.
  intros l FB. unfold to_bytes. rewrite map_map. induction FB as [|x l Hx FB IH]; cbn; [reflexivity|]. f_equal; [| exact IH].
  apply unsigned_lit8. exact Hx.
Qed.

(** 11-15 D17b/DU/Sp/H_sergz.v l.78 *)
Lemma zx32_lo_kiu : forall v, 0 <= v < 2^32 -> zx32 (Z_to_bv 64 v) = Z_to_bv 64 v.
Proof. intros v Hv. unfold zx32. rewrite unsigned_lit by lia. rewrite Z.mod_small by lia. reflexivity. Qed.

(** 11-15 D17b/DU/Sp/H_sergz.v l.240 *)
Lemma rw_cells_C1_at_kiu : forall m X (cs1 cs2 : list cell) (b : bv 8) Y,
  rw_cells psegs m X (cs1 ++ C1 b :: cs2) -> Y = X + Z.of_nat (cells_size cs1) -> bytes_at psegs m Y [b].
Proof. intros m X cs1 cs2 b Y H ->. exact (rw_cells_C1_bytes m X cs1 cs2 b H). Qed.

(** 11-15 D17b/DU/Sp/H_sergz.v l.292 *)
Lemma u64_words_kiu : forall x, 0 <= x < 2^64 ->
  DslState.ser_u32 (bv_swrap 32 (x + 0)) ++ DslState.ser_u32 (Z.shiftr (bv_signed (Z_to_bv 64 x)) 32) = DslState.ser_u64 x.
Proof. intros x Hx. rewrite Z.add_0_r, ser_u32_swrap, (ld_hi x Hx), ser_u64_split. reflexivity. Qed.

(** 11-15 D17b/DU/Sp/H_serkinfB.v l.64 *)
Lemma ro_cells_xport_kiu : forall W m m' A cs, ro_cells psegs m A cs -> munch W m m' -> disjoint_from W A (Z.of_nat (cells_size cs)) ->
  ro_cells psegs m' A cs.
Proof.
  intros W m m' A cs [WF BY] MU D. split; [exact WF|]. eapply bytes_at_transport; [exact BY| exact MU|].
  rewrite cells_bytes_length by exact WF. exact D.
Qed.

(** 11-15 D17b/DU/Sp/H_serkinfB.v l.95: strm->msg's string as dsl_ser_str writes it: the model's ser_msg *)
Lemma msg_fold_kiu : forall m z ma, mem_inv psegs m -> zmsgU (zs_msg z) = Some ma ->
  DslState.ser_str (if ma =? 0 then None else Some (map bv_unsigned (to_bytes (zmsg (zs_msg z))))) = DslZlib.ser_msg z.
Proof.
  intros m z ma MI ZM. unfold DslZlib.ser_msg. destruct (Z.eq_dec ma 0) as [EM|NM].
  - pose proof (proj1 (zmsgU_null _ _ ZM) EM) as EN. rewrite EN, EM. reflexivity.
  - replace (ma =? 0) with false by (symmetry; apply Z.eqb_neq; exact NM).
    replace (zs_msg z =? MSG_NULL) with false
      by (symmetry; apply Z.eqb_neq; intros X; exact (NM (proj2 (zmsgU_null _ _ ZM) X))).
    pose proof (zmsgU_str m _ ma MI ZM NM) as (_ & _ & _ & _ & _ & EFB).
    rewrite (to_bytes_unsigned_kiu _ EFB). reflexivity.
Qed.

(** 11-15 D17b/DU/Sp/H_serkinfB.v l.124: a munching call's step as client preservation *)
Lemma rpres_of_munch_kiu {rc : runConstT} : forall LB SP (X : Z -> Prop) W m m', munch W m m' -> wmono psegs m m' ->
  (forall a, 0 <= a < 2^64 -> ~ X a -> outside W a) -> rpres LB SP X m m'.
Proof. intros LB SP X W m m' MU WM COV a Ha _ NX. split; [| apply WM]. apply MU. rewrite wa_unsigned by lia. apply COV; assumption. Qed.

(** 11-15 D17b/DU/Sp/H_serkinfB.v l.129: a long as two words (inflateMark's result) *)
Lemma ser_i64_long_kiu : forall v, DslState.ser_i64 v = DslState.ser_u32 v ++ DslState.ser_u32 ((v mod 2^64) / 2^32).
Proof.
  intros v. unfold DslState.ser_i64, m64, ones64. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  change (le_bytes 8 (v mod 2^64)) with (DslState.ser_u64 (v mod 2^64)). rewrite ser_u64_split. f_equal.
  apply ser_u32_mod. apply Z.mod_mod_divide. exists (2^32). reflexivity.
Qed.

(* ===================================================================== *)
(** **     copies: the head's tactics (11-15 D17b/DU/Sp/H_serkdK.v l.40-92)   *)
(* ===================================================================== *)
Ltac xkd_kiu mo mn MU WM :=
  repeat match goal with
  | H : mem_inv psegs mo |- _ => clear H
  | H : scells mo _ _ |- _ => clear H
  | H : rw_cells psegs mo _ [C8 (Z_to_bv 64 (fnv64 _)); _; _] |- _ => clear H
  | H : stk psegs mo ?l ?hh |- _ =>
      first [ let T := fresh "STx" in
              assert (T : stk psegs mn l hh) by (eapply stk_transport_disjoint; [exact H| exact MU| exact WM| cbn; lia]); clear H
            | clear H ]
  | H : rw_cells psegs mo ?X ?cs |- _ =>
      first [ let T := fresh "RC" in
              assert (T : rw_cells psegs mn X cs) by (eapply rw_cells_transport; [exact H| exact MU| exact WM| cbn; lia]); clear H
            | clear H ]
  | H : ro_cells psegs mo ?X ?cs |- _ =>
      first [ let T := fresh "RO" in
              assert (T : ro_cells psegs mn X cs) by (eapply ro_cells_xport_kiu; [exact H| exact MU| cbn; lia]); clear H
            | clear H ]
  end.

Ltac sc_exact_kiu := match goal with H : rw_cells psegs _ _ [C8 (Z_to_bv 64 (fnv64 _)); _; _] |- _ => exact H end.

Ltac macc_kiu MU WM :=
  match type of MU with munch _ ?mo ?mn =>
  match goal with
  | MUA : munch [(?a, ?b); (?c, ?d)] ?m0 mo, WMA : wmono psegs ?m0 mo |- _ =>
      let T1 := fresh "MUA" in let T2 := fresh "WMA" in
      assert (T1 : munch [(a, b); (c, d)] m0 mn)
        by (eapply munch_trans; [exact MUA| eapply munch_weaken; [| exact MU]]; unfold sub_fp; cbn [outside];
            intros ? HX; decompose [and] HX; repeat split; try exact I; lia);
      assert (T2 : wmono psegs m0 mn) by (eapply wmono_trans; [exact WMA| exact WM]);
      clear MUA WMA MU WM
  end end.

(** one dsl_ser_u32(S, v) call at sp = SP returning to dsl_serialize + off (the head: munch accounting) *)
Ltac u32d_kiu SP off :=
  eapply evt_cut;
  [ eapply (dsl_ser_u32_spec SP); [assumption| eassumption| lia| assumption| reflexivity| assumption| assumption| assumption| lia| sc_exact_kiu] |];
  let ms := fresh "ms" in let PO := fresh "PO" in let mN := fresh "mk" in let MUn := fresh "MU" in let WMn := fresh "WM" in
  let MIn := fresh "MI" in let STn := fresh "ST" in let SCn := fresh "SC" in
  intros ms PO; destruct PO as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & mN & -> & MUn & WMn & MIn & STn & SCn);
  unfold scells in SCn;
  rewrite (ret_pc_even (addr! (AddrU.f_dsl_serialize + off))) by (cbn; lia);
  match type of MUn with munch _ ?mo _ => xkd_kiu mo mN MUn WMn end;
  macc_kiu MUn WMn.

Ltac w32d_kiu := match goal with H : rw_cells psegs _ _ [C8 (Z_to_bv 64 (fnv64 _)); _; _] |- _ =>
               first [rewrite lw_lo in H| rewrite ld_lo in H| rewrite Z.add_0_r, ser_u32_swrap in H] end.
Ltac i64fd_kiu t := match goal with H : rw_cells psegs _ _ [C8 (Z_to_bv 64 (fnv64 _)); _; _] |- _ =>
                  rewrite <- app_assoc in H; rewrite (i64_words t) in H by lia end.
Ltac u64fd_kiu x := match goal with H : rw_cells psegs _ _ [C8 (Z_to_bv 64 (fnv64 _)); _; _] |- _ =>
                  rewrite <- app_assoc in H; first [rewrite (u64_words x) in H by lia| rewrite (u64_words_kiu x) in H by lia] end.

(* ===================================================================== *)
(** ** the head: entry (kind 4) to + 0xec (11-15 H_serki1.ki_s1; r2 plain P_serki1.pki_s1)   *)
(* ===================================================================== *)
Section KIU1.
  Context {rc : runConstT}.

  (** entry to + 0xa8: the prologue, the tag, n, the UBSan checks, total_in, total_out *)
  Lemma kiu_s1a : forall (Q : machine_state -> Prop) (SPF lo A pv n ti to : Z) (s : list Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegs m -> stk psegs m lo SPF -> ATOP <= lo -> lo + 16384 + 64 <= SPF -> SPF mod 16 = 0 -> SPF + 1200 <= 2^47 ->
    bv_unsigned x1 mod 2 = 0 ->
    A mod 8 = 0 -> SPF <= A -> A + 20 <= SPF + 448 -> scells m A s ->
    0 < pv -> pv mod 8 = 0 -> pv + 112 <= lo -> 0 <= n < 2^64 ->
    rw_cells psegs m (pv + AddrU.o_z_stream__total_in) [C8 (Z_to_bv 64 ti)] ->
    rw_cells psegs m (pv + AddrU.o_z_stream__total_out) [C8 (Z_to_bv 64 to)] -> 0 <= ti < 2^64 -> 0 <= to < 2^64 ->
    (forall (m' : mem) (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 : word) (j4 j3 j4' : list byte),
       mem_inv psegs m' -> stk psegs m' lo (SPF + -48) ->
       rw_cells psegs m' (SPF + -48) [CB 4 j4; C1 (Z_to_bv 8 73); CB 3 j3; C4 z64; CB 4 j4'; C8 x18; C8 x9; C8 x8; C8 x1] ->
       scells m' A (s ++ DslState.ser_tag 73 ++ DslState.ser_u32 n ++ DslState.ser_u64 ti ++ DslState.ser_u64 to) ->
       munch [(lo, SPF); (A, A + 20)] m m' -> wmono psegs m m' ->
       evt psegs Q
         (MS (mkR y1 (Z_to_bv 64 (SPF + -48)) x3 x4 y5 y6 y7 (Z_to_bv 64 A) (Z_to_bv 64 pv)
                  y10 y11 y12 y13 y14 y15 y16 y17 y18 x19 x20
                  x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
             F (Z_to_bv 64 (addr! (AddrU.f_dsl_serialize + 0xa8))) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 4) (Z_to_bv 64 pv) (Z_to_bv 64 n) (Z_to_bv 64 A) x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 KIU_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros MI ST CE LOSP A16 SPH RA A8 ASP AV SC P0 P8 PVLO NR Z_ti Z_to ZR_ti ZR_to K.
    unfold scells in SC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof (munch_refl [(lo, SPF); (A, A + 20)] m) as MUA. pose proof (wmono_refl psegs m) as WMA.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (AL48 : (SPF + -48) mod 16 = 0) by (clear - A16; Z.div_mod_to_equations; lia).
    assert (A0 : 0 < A) by lia. assert (AB64 : A + 24 <= 2^64) by lia.
    unfold KIU_ENTRY.
    (* prologue: addi sp,-48 ; sd ra s0 s1 s2 ; mv s0,a3 ; mv s2,a2 ; addi a2,a0,-1 ; li a3,2 ; mv s1,a1 ; bltu a2,a3 *)
    zstep. carve_frame 48%nat ST. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. zstep. zstep. br_f B0. try clear B0.
    (* li a1,3 ; beq a0,a1 ; li a1,4 ; bne a0,a1 *)
    zstep. zstep. br_f B0. try clear B0. zstep. zstep. br_f B0. try clear B0.
    (* +0x3c: sw zero,8(sp) ; li a0,73 ; sb a0,4(sp) ; addi a1,sp,4 ; li a2,1 ; mv a0,s0 ; jal dsl_ser_bytes *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    match goal with H : rw_cells psegs _ (SPF + -48) _ |- _ => rename H into FR0 end.
    eapply evt_cut.
    { eapply (dsl_ser_bytes_spec A (SPF + -44) 1 s);
        [exact A8| exact A0| exact AB64| eapply (rw_cells_C1_at_kiu _ _ [CB 4 _]); [exact FR0| cbn; lia]| lia| reflexivity| lia| assumption| sc_exact_kiu]. }
    intros ms1 PO1. destruct PO1 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & mq1 & -> & MU1 & WM1 & MI1 & SC1). unfold scells in SC1.
    replace (map bv_unsigned [Z_to_bv 8 73]) with (DslState.ser_tag 73) in SC1 by reflexivity.
    rewrite (ret_pc_even (addr! (AddrU.f_dsl_serialize + 0x58))) by (cbn; lia).
    match type of MU1 with munch _ ?mo _ => xkd_kiu mo mq1 MU1 WM1 end. macc_kiu MU1 WM1.
    (* n: sext.w a1,s2 ; mv a0,s0 ; jal *)
    zstep. zstep. zstep. u32d_kiu (SPF + -48) 0x64. w32d_kiu.
    (* beqz s1 ; andi a0,s1,7 ; bnez a0 (the UBSan checks, not taken) *)
    zstep. br_f B0. try clear B0. zstep. zstep. rewrite (land7_mod8 pv) by lia. br_f B0. try clear B0.
    (* total_in, total_out, adler: ld s2,off(s1) ; sext.w ; mv ; jal ; srai 32 ; mv ; jal *)
    zstep. zstep. zstep. zstep. u32d_kiu (SPF + -48) 0x80. zstep. zstep. zstep. u32d_kiu (SPF + -48) 0x8c. u64fd_kiu ti.
    zstep. zstep. zstep. zstep. u32d_kiu (SPF + -48) 0x9c. zstep. zstep. zstep. u32d_kiu (SPF + -48) 0xa8. u64fd_kiu to.
    match goal with H : rw_cells psegs _ (SPF + -48) _ |- _ => rename H into FR1 end.
    eapply K; [eassumption| eassumption| exact FR1| | eassumption| eassumption].
    unfold scells. match goal with H : rw_cells psegs _ A [C8 (Z_to_bv 64 (fnv64 _)); _; _] |- _ => rewrite <- !app_assoc in H; exact H end.
  Qed.

  (** + 0xa8 to + 0xec: adler, data_type, msg *)
  Lemma kiu_s1b : forall (Q : machine_state -> Prop) (SPF lo A pv ma : Z) (z : zstrm) (s : list Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (j4 j3 j4' : list byte) (r1 r8 r9 r18 : word)
      (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegs m -> stk psegs m lo (SPF + -48) -> ATOP <= lo -> lo + 16384 + 64 <= SPF -> SPF mod 16 = 0 -> SPF + 1200 <= 2^47 ->
    A mod 8 = 0 -> SPF <= A -> A + 20 <= SPF + 448 -> scells m A s ->
    rw_cells psegs m (SPF + -48) [CB 4 j4; C1 (Z_to_bv 8 73); CB 3 j3; C4 z64; CB 4 j4'; C8 r18; C8 r9; C8 r8; C8 r1] ->
    0 < pv -> pv mod 8 = 0 -> pv + 112 <= lo ->
    rw_cells psegs m (pv + AddrU.o_z_stream__adler) [C8 (Z_to_bv 64 (zs_adler z))] ->
    rw_cells psegs m (pv + AddrU.o_z_stream__data_type) [C4 (Z_to_bv 64 (zs_data_type z))] ->
    zmsgU (zs_msg z) = Some ma -> rw_cells psegs m (pv + AddrU.o_z_stream__msg) [C8 (Z_to_bv 64 ma)] ->
    0 <= zs_adler z < 2^64 -> -2^31 <= zs_data_type z < 2^31 ->
    (forall (m' : mem) (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 : word),
       mem_inv psegs m' -> stk psegs m' lo (SPF + -48) ->
       rw_cells psegs m' (SPF + -48) [CB 4 j4; C1 (Z_to_bv 8 73); CB 3 j3; C4 z64; CB 4 j4'; C8 r18; C8 r9; C8 r8; C8 r1] ->
       scells m' A (s ++ DslState.ser_u64 (zs_adler z) ++ DslState.ser_i64 (zs_data_type z) ++ DslZlib.ser_msg z) ->
       munch [(lo, SPF); (A, A + 20)] m m' -> wmono psegs m m' ->
       evt psegs Q
         (MS (mkR y1 (Z_to_bv 64 (SPF + -48)) x3 x4 y5 y6 y7 (Z_to_bv 64 A) (Z_to_bv 64 pv)
                  y10 y11 y12 y13 y14 y15 y16 y17 y18 x19 x20
                  x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
             F (Z_to_bv 64 (addr! (AddrU.f_dsl_serialize + 0xec))) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 (SPF + -48)) x3 x4 x5 x6 x7 (Z_to_bv 64 A) (Z_to_bv 64 pv) x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrU.f_dsl_serialize + 0xa8))) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros MI ST CE LOSP A16 SPH A8 ASP AV SC FR P0 P8 PVLO Z_ad Z_dt ZMA Z_msg ZR_ad ZR_dt K.
    unfold scells in SC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof (munch_refl [(lo, SPF); (A, A + 20)] m) as MUA. pose proof (wmono_refl psegs m) as WMA.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (AL48 : (SPF + -48) mod 16 = 0) by (clear - A16; Z.div_mod_to_equations; lia).
    assert (A0 : 0 < A) by lia. assert (AB64 : A + 24 <= 2^64) by lia.
    assert (MAR : 0 <= ma < lo).
    { destruct (Z.eq_dec ma 0) as [->|NM]; [lia|].
      pose proof (zmsgU_str m _ ma MI ZMA NM) as (_ & _ & _ & _ & EPR & _). lia. }
    (* adler: ld s2,96(s1) ; sext.w ; mv ; jal ; srai 32 ; mv ; jal *)
    zstep. zstep. zstep. zstep. u32d_kiu (SPF + -48) 0xb8. zstep. zstep. zstep. u32d_kiu (SPF + -48) 0xc4. u64fd_kiu (zs_adler z).
    (* data_type: lw s2,88(s1) ; mv ; mv ; jal ; srai 31 ; mv ; jal *)
    zstep. zstep. zstep. zstep. u32d_kiu (SPF + -48) 0xd4. zstep. zstep. zstep. u32d_kiu (SPF + -48) 0xe0. i64fd_kiu (zs_data_type z).
    (* msg: ld a1,48(s1) ; mv a0,s0 ; jal dsl_ser_str *)
    zstep. zstep. zstep.
    match goal with MIc : mem_inv psegs ?mc |- _ =>
    eapply evt_cut;
    [ eapply (dsl_ser_str_spec (SPF + -48) lo A ma _ (to_bytes (zmsg (zs_msg z))) (to_bytes (zmsg_slackU (zs_msg z))) mc);
      [exact MIc| eassumption| lia| exact AL48| reflexivity| exact A8| exact A0| exact AB64| lia| sc_exact_kiu| lia| ] | ] end.
    { intros PN.
      match goal with MIc : mem_inv psegs ?mc |- bytes_at psegs ?mc _ _ /\ _ =>
        destruct (zmsgU_str mc (zs_msg z) ma MIc ZMA PN) as (ESTR & ENONUL & ESL & ELEN & EPR & EFB) end.
      split; [exact ESTR|]. split; [exact ENONUL|]. rewrite ESL.
      split; [pose proof (Z.mod_pos_bound (- (ma + Z.of_nat (length (to_bytes (zmsg (zs_msg z)))) + 1)) 8 ltac:(lia)); cbn; lia|].
      split; [lia| left; lia]. }
    intros msg' POm.
    destruct POm as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & mqm & -> & MUm & WMm & MIm & STm & SCm).
    unfold scells in SCm. rewrite (msg_fold_kiu mqm z ma MIm ZMA) in SCm.
    rewrite (ret_pc_even (addr! (AddrU.f_dsl_serialize + 0xec))) by (cbn; lia).
    match type of MUm with munch _ ?mo _ => xkd_kiu mo mqm MUm WMm end. macc_kiu MUm WMm.
    match goal with H : rw_cells psegs _ (SPF + -48) _ |- _ => rename H into FR1 end.
    eapply K; [eassumption| eassumption| exact FR1| | eassumption| eassumption].
    unfold scells. rewrite <- !app_assoc in SCm. exact SCm.
  Qed.

  (** the head, entry to + 0xec, from the z_stream's representation (kiu_s1a then kiu_s1b) *)
  Lemma kiu_s1 : forall (Q : machine_state -> Prop) (SPF lo A pv n S : Z) (z : zstrm) (s : list Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegs m -> stk psegs m lo SPF -> ATOP <= lo -> lo + 16384 + 64 <= SPF -> SPF mod 16 = 0 -> SPF + 1200 <= 2^47 ->
    bv_unsigned x1 mod 2 = 0 ->
    A mod 8 = 0 -> SPF <= A -> A + 20 <= SPF + 448 -> scells m A s ->
    0 < pv -> pv mod 8 = 0 -> pv + 112 <= lo -> zsrep m pv S z -> 0 <= n < 2^64 ->
    (forall (m' : mem) (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 : word) (j4 j3 j4' : list byte),
       mem_inv psegs m' -> stk psegs m' lo (SPF + -48) ->
       rw_cells psegs m' (SPF + -48) [CB 4 j4; C1 (Z_to_bv 8 73); CB 3 j3; C4 z64; CB 4 j4'; C8 x18; C8 x9; C8 x8; C8 x1] ->
       scells m' A (s ++ ZSerPub.ser_zhead 73 n z) -> munch [(lo, SPF); (A, A + 20)] m m' -> wmono psegs m m' ->
       evt psegs Q
         (MS (mkR y1 (Z_to_bv 64 (SPF + -48)) x3 x4 y5 y6 y7 (Z_to_bv 64 A) (Z_to_bv 64 pv)
                  y10 y11 y12 y13 y14 y15 y16 y17 y18 x19 x20
                  x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
             F (Z_to_bv 64 (addr! (AddrU.f_dsl_serialize + 0xec))) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 4) (Z_to_bv 64 pv) (Z_to_bv 64 n) (Z_to_bv 64 A) x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 KIU_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros MI ST CE LOSP A16 SPH RA A8 ASP AV SC P0 P8 PVLO ZS NR K.
    destruct ZS as (Z_st & Z_za & Z_zf & Z_op & Z_ti & Z_to & Z_dt & Z_ad & (ma & ZMA & Z_msg) & _
                    & ZR_ti & ZR_to & ZR_ad & ZR_dt & _).
    eapply kiu_s1a; [exact MI| exact ST| exact CE| exact LOSP| exact A16| exact SPH| exact RA| exact A8| exact ASP| exact AV| exact SC
                    | exact P0| exact P8| exact PVLO| exact NR| exact Z_ti| exact Z_to| exact ZR_ti| exact ZR_to|].
    intros m1 y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 j4 j3 j4' MI1 ST1 FR1 SC1 MU1 WM1.
    assert (C_ad : rw_cells psegs m1 (pv + AddrU.o_z_stream__adler) [C8 (Z_to_bv 64 (zs_adler z))])
      by (eapply rw_cells_transport; [exact Z_ad| exact MU1| exact WM1| cbn; lia]).
    assert (C_dt : rw_cells psegs m1 (pv + AddrU.o_z_stream__data_type) [C4 (Z_to_bv 64 (zs_data_type z))])
      by (eapply rw_cells_transport; [exact Z_dt| exact MU1| exact WM1| cbn; lia]).
    assert (C_msg : rw_cells psegs m1 (pv + AddrU.o_z_stream__msg) [C8 (Z_to_bv 64 ma)])
      by (eapply rw_cells_transport; [exact Z_msg| exact MU1| exact WM1| cbn; lia]).
    eapply kiu_s1b; [exact MI1| exact ST1| exact CE| exact LOSP| exact A16| exact SPH| exact A8| exact ASP| exact AV| exact SC1| exact FR1
                    | exact P0| exact P8| exact PVLO| exact C_ad| exact C_dt| exact ZMA| exact C_msg| exact ZR_ad| exact ZR_dt|].
    intros m2 z1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z18 z28 z29 z30 z31 MI2 ST2 FR2 SC2 MU2 WM2.
    eapply K; [exact MI2| exact ST2| exact FR2| | eapply munch_trans; [exact MU1| exact MU2]| eapply wmono_trans; [exact WM1| exact WM2]].
    unfold scells, ZSerPub.ser_zhead in *. rewrite <- !app_assoc in SC2. exact SC2.
  Qed.
End KIU1.

(* ===================================================================== *)
(** ** the tail: + 0xec to the return (11-15 H_serkinfB.kinf_tail; r2 plain P_serkinfB.pkinf_tail)   *)
(* ===================================================================== *)
(** what the walk's calls may write: the stack below dsl_serialize's caller, S's 20 bytes, dsl.c's ser_win
    (11-15 H_serkinfB.v l.291) *)
Definition kinf_X (SPF lo A : Z) (a : Z) : Prop := (lo <= a < SPF) \/ (A <= a < A + 20) \/ (SERWIN <= a < SERWIN + 32768).

Section KIU2.
  Context {rc : runConstT}.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
  Hypothesis ZI : zi_libDU srep_inf.

  (** dsl_serialize's post on the K_INF path (11-15 H_serkinfB.v l.295, without its ser_win cells conjunct: the close
      (SerFrameU.minvc_close_serU) does not read them, and carrying a 32 KiB CB cell costs seconds per sentence) *)
  Definition kinf_post (x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (F : bvmap 5 word) (ra : word)
      (SPF lo ab A : Z) (LB : list block) (st : PState) (L : N -> option block) (HA : Z -> option Z) (pv : Z) (z : zstrm)
      (ist : inflate_state) (s out : list Z) (m : mem) : machine_state -> Prop :=
    fun ms' => exists (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (fc' : bv 32) (m' : mem) (errv' : word),
      ms' = MS (mkR ra (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                   x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc ra) fc' None m' (seg_rom psegs)
      /\ frm0 fc'
      /\ rpres LB SPF (kinf_X SPF lo A) m m'
      /\ mem_inv psegs m' /\ stk psegs m' lo SPF /\ RHEAP st LB m' /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab
      /\ srep_inf m' L HA pv z ist
      /\ scells m' A (s ++ out).

  (*     copies, 11-15 H_serkinfB.v l.144-332 (names suffixed _kiu; offsets are the callers') *)
  Ltac xk_kiu mo mn MU WM :=
    repeat match goal with
    | H : mem_inv psegs mo |- _ => clear H
    | H : scells mo _ _ |- _ => clear H
    | H : rw_cells psegs mo _ [C8 (Z_to_bv 64 (fnv64 _)); _; _] |- _ => clear H
    | H : stk psegs mo ?l ?hh |- _ =>
        first [ let T := fresh "STx" in
                assert (T : stk psegs mn l hh) by (eapply stk_transport_disjoint; [exact H| exact MU| exact WM| cbn; lia]); clear H
              | clear H ]
    | H : rw_cells psegs mo ?X ?cs |- _ =>
        first [ let T := fresh "RC" in
                assert (T : rw_cells psegs mn X cs) by (eapply rw_cells_transport; [exact H| exact MU| exact WM| cbn; lia]); clear H
              | clear H ]
    | H : ro_cells psegs mo ?X ?cs |- _ =>
        first [ let T := fresh "RO" in
                assert (T : ro_cells psegs mn X cs) by (eapply ro_cells_xport_kiu; [exact H| exact MU| cbn; lia]); clear H
              | clear H ]
    | H : srep_inf mo ?L ?HA ?pv ?z ?st |- _ =>
        first [ let T := fresh "SR" in
                assert (T : srep_inf mn L HA pv z st)
                  by (eapply srep_inf_frame; [exact H|]; intros a Ha; apply MU;
                      match goal with FP : forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> 0 <= a < ?l0 |- _ =>
                        pose proof (FP a Ha) as Hal; rewrite wa_unsigned by lia; cbn; lia end); clear H
              | clear H ]
    | H : RHEAP ?s0 ?LB mo |- _ =>
        first [ let T := fresh "HPx" in
                assert (T : RHEAP s0 LB mn)
                  by (eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact H| exact MU| exact WM| apply Forall_forall; intros iv Hiv; repeat (destruct Hiv as [<-|Hiv]; [left; cbn; lia|]); destruct Hiv]); clear H
              | clear H ]
    | H : rauxv_ok mo ?B |- _ =>
        first [ let T := fresh "AUx" in
                assert (T : rauxv_ok mn B)
                  by (eapply rauxv_ok_frame; [exact H| exact MU| exact WM| apply Forall_forall; intros iv Hiv; repeat (destruct Hiv as [<-|Hiv]; [cbn; unfold RAUXV_CELL in *; lia|]); destruct Hiv]); clear H
              | clear H ]
    end.

  Ltac pra_kiu MU WM :=
    match type of MU with munch _ ?mo ?mn =>
    match goal with PRA : rpres ?LB ?SP ?X ?m0 mo |- _ =>
      let T := fresh "PRA" in
      assert (T : rpres LB SP X m0 mn)
        by (eapply rpres_trans; [exact PRA| eapply rpres_of_munch_kiu; [exact MU| exact WM|]];
            intros a Ha NX; cbv beta in NX; cbn [outside]; repeat split; try exact I; intros HH; apply NX; lia);
      clear PRA MU WM
    end end.

  Ltac u32r_kiu SP off :=
    eapply evt_cut;
    [ eapply (dsl_ser_u32_spec SP); [assumption| eassumption| lia| assumption| reflexivity| assumption| assumption| assumption| lia| sc_exact_kiu] |];
    let ms := fresh "ms" in let PO := fresh "PO" in let mN := fresh "mk" in let MUn := fresh "MU" in let WMn := fresh "WM" in
    let MIn := fresh "MI" in let STn := fresh "ST" in let SCn := fresh "SC" in
    intros ms PO; destruct PO as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & mN & -> & MUn & WMn & MIn & STn & SCn);
    unfold scells in SCn;
    rewrite (ret_pc_even (addr! (AddrU.f_dsl_serialize + off))) by (cbn; lia);
    match type of MUn with munch _ ?mo _ => xk_kiu mo mN MUn WMn end;
    pra_kiu MUn WMn.

  Ltac xr_kiu mo mn PR :=
    repeat match goal with
    | H : mem_inv psegs mo |- _ => clear H
    | H : stk psegs mo _ _ |- _ => clear H
    | H : RHEAP _ _ mo |- _ => clear H
    | H : rauxv_ok mo _ |- _ => clear H
    | H : srep_inf mo _ _ _ _ _ |- _ => clear H
    | H : rw_cells psegs mo ?X ?cs |- _ =>
        first [ let T := fresh "RC" in
                assert (T : rw_cells psegs mn X cs)
                  by (eapply rpres_rw_cells; [exact PR| exact H| cbn [cells_size csize Nat.add];
                        first [left; lia| right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, SERWIN in *; cbn; lia] |
                        intros ? ? [] ]); clear H
              | clear H ]
    end.

  Ltac m32_kiu :=
    apply ser_u32_mod;
    unfold sx32, bv_signed, bv_swrap, bv_wrap, bv_half_modulus, bv_modulus;
    rewrite ?Z_to_bv_unsigned; unfold bv_wrap, bv_modulus;
    change (2 ^ Z.of_N 64) with 18446744073709551616; change (2 ^ Z.of_N 32) with 4294967296;
    change (Z.div 18446744073709551616 2) with 9223372036854775808; change (Z.div 4294967296 2) with 2147483648;
    change 18446744073709551615 with (Z.ones 64); rewrite ?Z.land_ones by lia;
    rewrite ?Z.shiftr_div_pow2 by lia;
    change (2^31) with 2147483648; change (2^32) with 4294967296; change (2^64) with 18446744073709551616;
    Z.div_mod_to_equations; lia.
  Ltac sch_kiu H := match goal with X : rw_cells psegs _ _ [C8 (Z_to_bv 64 (fnv64 _)); _; _] |- _ => let Y := fresh in rename X into H end.
  Ltac u32g_kiu x := let H := fresh "SCx" in sch_kiu H;
    match type of H with context [?p ++ DslState.ser_u32 ?a] =>
      replace (DslState.ser_u32 a) with (DslState.ser_u32 x) in H by m32_kiu end.
  Ltac i64long_kiu v := let H := fresh "SCx" in sch_kiu H;
    match type of H with context [(?p ++ DslState.ser_u32 ?a) ++ DslState.ser_u32 ?b] =>
      rewrite <- (app_assoc p (DslState.ser_u32 a) (DslState.ser_u32 b)) in H;
      replace (DslState.ser_u32 a ++ DslState.ser_u32 b) with (DslState.ser_i64 v) in H
        by (rewrite ser_i64_long_kiu; f_equal; m32_kiu) end.

  Ltac zpre_k_kiu SREP HP ERR AUX MI ST CE LOSP AB ABB A16 FRM P0 P8 PCR PBL :=
    unfold zi_pure_pre; rewrite !unsigned_lit by lia;
    split; [exact SREP|]; split; [exact HP|]; split; [exact ERR|]; split; [exact AUX|]; split; [exact MI|];
    split; [exact ST|]; split; [exact CE|]; split; [unfold ZI_STACK_U; lia|]; split; [lia|]; split; [exact ABB|];
    split; [exact A16|]; split; [reflexivity|]; split; [reflexivity|]; split; [exact FRM|];
    split; [exact P0|]; split; [exact P8|]; split; [exact PCR| exact PBL].
  Ltac zpre_g_kiu := unfold zi_pure_pre; rewrite !unsigned_lit by lia;
    do 17 (split; [first [eassumption| reflexivity| unfold ZI_STACK_U; lia| lia]|]); first [eassumption| reflexivity| lia].

  (** the epilogue from + 0x2e8 (li a0,0 ; ld ra s0 s1 s2 ; addi sp,48 ; ret); the frame in three parts (8 bytes, dict_len, 36) *)
  Ltac kepi_kiu SPF :=
    zstep; zstep; zstep; zstep; zstep;
    match goal with D : rw_cells psegs ?mm (SPF + -48) _, ST : stk psegs ?mm ?lo (SPF + -48) |- _ =>
      release_frame D ST (SPF + -40) end;
    match goal with D : rw_cells psegs ?mm (SPF + -40) _, ST : stk psegs ?mm ?lo (SPF + -40) |- _ =>
      release_frame D ST (SPF + -36) end;
    match goal with D : rw_cells psegs ?mm (SPF + -36) _, ST : stk psegs ?mm ?lo (SPF + -36) |- _ =>
      release_frame D ST SPF end;
    zstep; zstep; apply evt_done.

  Ltac kfin_kiu :=
    unfold kinf_post; do 17 eexists; split; [reflexivity|];
    split; [eassumption|]; split; [unfold kinf_X; eassumption|];
    split; [eassumption|]; split; [eassumption|]; split; [eassumption|];
    split; [match goal with H : rw_cells psegs _ RERRNO _ |- _ => exact H end|];
    split; [eassumption|]; split; [eassumption|]; unfold scells.

  (** THE TAIL: from dsl_ser_str's return (dsl_serialize + 0xec) to dsl_serialize's return *)
  Lemma kiu_tail : forall (SPF lo ab A pv : Z) (st : PState) (LB : list block) (L : N -> option block) (HA : Z -> option Z)
      (z : zstrm) (ist : inflate_state) (s : list Z) (m0 m : mem) (errv : word) (junk : list byte) (F : bvmap 5 word) (fc : bv 32)
      (j4 j3 j4' : list byte) (b4 : bv 8) (w0 : word) (r1 r8 r9 r18 : word)
      (x1 x3 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegs m -> stk psegs m lo (SPF + -48) -> ATOP <= lo -> lo + 16384 + 64 <= SPF -> SPF mod 16 = 0 -> SPF + 1200 <= ab ->
    ab <= 2^47 -> frm0 fc -> bv_unsigned r1 mod 2 = 0 ->
    A mod 8 = 0 -> SPF <= A -> A + 20 <= SPF + 448 ->
    rw_cells psegs m (SPF + -48) [CB 4 j4; C1 b4; CB 3 j3; C4 w0; CB 4 j4'; C8 r18; C8 r9; C8 r8; C8 r1] ->
    scells m A s ->
    srep_inf m L HA pv z ist -> RHEAP st LB m -> rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab ->
    0 < pv -> pv mod 8 = 0 -> rclient_range LB (SPF + -48) pv ZSTRM_SIZE' -> (forall b blk, In b (inf_blks ist) -> L b = Some blk -> In blk LB) ->
    (forall a, fp_strm pv a \/ fp_blks L (inf_blks ist) a -> 0 <= a < lo) ->
    rw_cells psegs m SERWIN [CB (Z.to_nat 32768) junk] ->
    (pv + 112 <= SERWIN \/ SERWIN + 32768 <= pv) -> (forall a, fp_blks L (inf_blks ist) a -> ~ (SERWIN <= a < SERWIN + 32768)) ->
    is_whave ist <= 32768 ->
    rpres LB SPF (kinf_X SPF lo A) m0 m ->
    evt psegs (kinf_post x3 (Z_to_bv 64 RATP) r8 r9 r18 x19 x20 x21 x22 x23 x24 x25 x26 x27 F r1 SPF lo ab A LB st L HA pv z ist s
                 (DslState.ser_i64 (InflateApi2.inflateMark_m ist) ++ DslZlib.ser_window (InflateApi2.inflateGetDictionary_m ist)) m0)
      (MS (mkR x1 (Z_to_bv 64 (SPF + -48)) x3 (Z_to_bv 64 RATP) x5 x6 x7 (Z_to_bv 64 A) (Z_to_bv 64 pv) x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrU.f_dsl_serialize + 0xec))) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros MI ST CE LOSP A16 AB ABB FRM R1E A8 ASP AV FR SC SREP HP ERR AUX P0 P8 PCR PBL FPLO SW PSW STW WH32 PRA.
    unfold scells in SC. unfold kinf_X in PRA. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (AL48 : (SPF + -48) mod 16 = 0) by (clear - A16; Z.div_mod_to_equations; lia).
    assert (A0 : 0 < A) by lia. assert (AB64 : A + 24 <= 2^64) by lia.
    assert (ERRLO : RERRNO + 4 <= lo) by (unfold RERRNO in *; lia).
    assert (SWLO : SERWIN + 32768 <= lo) by (unfold SERWIN; lia).
    (* ser_win's 32 KiB cell with an opaque size, so that no transport or unification computes the unary nat *)
    remember (Z.to_nat 32768) as K32 eqn:EK32 in SW.
    (* ==== mv a0,s1 ; jal inflateMark ==== *)
    zstep. zstep.
    eapply evt_cut.
    { eapply ((zi_mark _ ZI) st LB L HA m F fc errv) with (lo := lo) (ab := ab) (z := z) (ist := ist).
      zpre_k_kiu SREP HP ERR AUX MI ST CE LOSP AB ABB AL48 FRM P0 P8 PCR PBL. }
    cbv beta. intros ms1 [MK1 (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & fc1 & m1 & errv1 & -> & FRM1 & HP1 & ERR1 & AUX1 & MI1 & ST1 & PR1 & SREP1)].
    rewrite unsigned_lit in ST1, PR1 by lia.
    rewrite (ret_pc_even (addr! (AddrU.f_dsl_serialize + 0xf4))) by (cbn; lia).
    xr_kiu m m1 PR1.
    assert (PRA1 : rpres LB SPF (fun a => (lo <= a < SPF) \/ (A <= a < A + 20) \/ (SERWIN <= a < SERWIN + 32768)) m0 m1)
      by (eapply rpres_trans; [exact PRA| eapply rpres_weaken; [exact PR1| lia| intros ? X; exact X| intros ? []]]).
    clear PRA PR1.
    (* mark: mv s2,a0 ; sext.w a1,a0 ; mv a0,s0 ; jal ; sra a1,s2,32 ; mv a0,s0 ; jal *)
    zstep. zstep. zstep. zstep. u32r_kiu (SPF + -48) 0x104. zstep. zstep. zstep. u32r_kiu (SPF + -48) 0x110.
    i64long_kiu (InflateApi2.inflateMark_m ist).
    (* ==== auipc a0 ; addi a1,a0 (ser_win) ; addi a2,sp,8 ; mv a0,s1 ; jal inflateGetDictionary ==== *)
    destruct (InflateApi2.inflateGetDictionary_m ist) as [rcv dd] eqn:EGD.
    zstep. zstep. zstep. zstep. zstep.
    match goal with H : rw_cells psegs ?mc (SPF + -48) (CB 4 ?ja :: C1 ?bb :: CB 3 ?jb :: ?rest) |- _ =>
      pose proof (proj1 (rw_cells_app psegs mc (SPF + -48) [CB 4 ja; C1 bb; CB 3 jb] rest) H) as [F0 FRa]; clear H end.
    cbn [cells_size csize Nat.add] in FRa. replace (SPF + -48 + Z.of_nat 8) with (SPF + -40) in FRa by lia.
    match goal with H : rw_cells psegs ?mc (SPF + -40) (C4 ?w :: ?rest) |- _ =>
      pose proof (proj1 (rw_cells_app psegs mc (SPF + -40) [C4 w] rest) H) as [FD FRr]; clear H end.
    cbn [cells_size csize Nat.add] in FRr. replace (SPF + -40 + Z.of_nat 4) with (SPF + -36) in FRr by lia.
    assert (DL4 : (SPF + -40) mod 4 = 0) by (clear - A16; Z.div_mod_to_equations; lia).
    match goal with H : rw_cells psegs _ SERWIN [CB _ _] |- _ => rename H into SWc end.
    match goal with MIc : mem_inv psegs ?mc, SWc : rw_cells psegs ?mc SERWIN [CB _ ?jk] |- _ =>
      eapply evt_cut; [ eapply ((zi_getdict _ ZI) st LB L HA mc F fc1) with (lo := lo) (ab := ab) (z := z) (ist := ist) (dict := SERWIN) (dlp := SPF + -40) (junk := jk) |] end.
    1: zpre_g_kiu. 1: rewrite <- EK32; exact SWc. 1: unfold SERWIN; lia. 1: unfold SERWIN, RERRNO; lia. 1: unfold SERWIN, RAUXV_CELL; lia. 1: exact SWLO.
    1: exact FD. 1: exact DL4. 1: lia. 1: rewrite unsigned_lit by lia; lia. 1: right; unfold SERWIN; lia.
    1: destruct PSW; [right| left]; unfold ZSTRM_SIZE'; lia.
    1: right; pose proof (FPLO (pv + 111) ltac:(left; unfold fp_strm; change (Z.of_N DslZlib.SIZEOF_z_stream) with 112; lia)); unfold ZSTRM_SIZE'; lia.
    1: exact STW.
    1: exact WH32.
    cbv beta. intros ms4 PO4. rewrite EGD in PO4.
    destruct PO4 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & fc4 & m4 & -> & FRM4 & RCR & DDB & DDL & MU4 & WM4 & MI4 & ST4
                     & ERR4 & AUX4 & DC4 & DLc4 & SREP4).
    rewrite unsigned_lit in MU4, ST4 by lia.
    rewrite <- EK32 in DC4. clear SWc PSW STW WH32.   (* getdict's own premises: dead now, and PSW would split every lia *)
    rewrite (ret_pc_even (addr! (AddrU.f_dsl_serialize + 0x124))) by (cbn; lia).
    match goal with HPc : RHEAP st LB ?mc |- _ =>
      assert (HP4 : RHEAP st LB m4)
        by (eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HPc| exact MU4| exact WM4|];
            constructor; [right; left; unfold RLIBC, RCTX, RSSP_GUARD, RGOT_SSP, SERWIN; cbn; lia|];
            constructor; [left; cbn; lia|]; constructor; [left; cbn; lia| constructor]); clear HPc end.
    (* S's cells: outside GetDictionary's footprint *)
    match goal with H : rw_cells psegs ?mo A [C8 (Z_to_bv 64 (fnv64 ?l)); ?c2; ?c3] |- _ =>
      assert (SC4 : rw_cells psegs m4 A [C8 (Z_to_bv 64 (fnv64 l)); c2; c3])
        by (eapply rw_cells_transport; [exact H| exact MU4| exact WM4| cbn; lia]); clear H end.
    match type of MU4 with munch _ ?mo _ => xk_kiu mo m4 MU4 WM4 end.
    pra_kiu MU4 WM4.
    change Z_OK with 0 in DLc4.
    (* bnez a0 -> the -1 word at + 0x2dc *)
    zstep.
    destruct (Z.eqb_spec rcv 0) as [R0|R0].
    - subst rcv. br_f K0. clear K0. cbn [Z.eqb] in DLc4.
      (* lw a1,8(sp) ; lui a0,8 ; bltu a0,a1 (dict_len <= 32768 here) *)
      zstep. zstep. zstep.
      assert (ZL0 : 0 <= zlength dd) by exact (Zle_0_nat _).
      rewrite (sx32_small (zlength dd)) by lia. br_f K1. clear K1.
      (* mv a0,s0 ; jal dsl_ser_u32 (dict_len) *)
      zstep. zstep. u32r_kiu (SPF + -48) 0x13c. u32g_kiu (zlength dd).
      (* lwu a2,8(sp) ; auipc ; addi a1 (ser_win) ; j +0x2c8 ; mv a0,s0 ; jal dsl_ser_bytes *)
      zstep. zstep. zstep. zstep. zstep. zstep.
      rewrite (zx32_lo_kiu (zlength dd)) by lia.
      match goal with H : rw_cells psegs ?mm SERWIN [CB _ (to_bytes dd ++ ?jr)] |- _ =>
        pose proof H as [[_ BYW] _]; cbn [cells_bytes OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib.Cells.cbytes] in BYW; rewrite app_nil_r in BYW;
        apply bytes_at_app in BYW; destruct BYW as [BYW _]; clear H end.
      eapply evt_cut.
      { eapply (dsl_ser_bytes_spec A SERWIN (zlength dd) _ (to_bytes dd));
          [exact A8| exact A0| exact AB64| exact BYW| unfold SERWIN; lia| unfold to_bytes; rewrite length_map; reflexivity
          | lia| eassumption| sc_exact_kiu]. }
      intros ms6 PO6. destruct PO6 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & mk6 & -> & MU6 & WM6 & MI6 & SC6). unfold scells in SC6.
      rewrite (ret_pc_even (addr! (AddrU.f_dsl_serialize + 0x2d0))) by (cbn; lia).
      match type of MU6 with munch _ ?mo _ => xk_kiu mo mk6 MU6 WM6 end. pra_kiu MU6 WM6.
      rewrite (to_bytes_unsigned_kiu dd DDB) in SC6.
      (* j +0x2e8 *)
      zstep.
      kepi_kiu SPF. kfin_kiu.
      cbn [DslZlib.ser_window]. change Z_OK with 0. cbn [Z.eqb andb].
      rewrite (proj2 (Z.leb_le _ 32768)) by (first [lia| unfold Prelim.zlength, ZIface.zlength in *; lia]).
      rewrite <- !app_assoc in SC6. exact SC6.
    - assert (KE : bv_eqb (Z_to_bv 64 rcv) z64 = false).
      { unfold bv_eqb. apply Z.eqb_neq. replace (bv_unsigned z64) with 0 by reflexivity.
        rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with 18446744073709551616.
        Z.div_mod_to_equations; lia. }
      (* rcv <> 0 as a boolean fact: the <> would split every lia of the calls below in two *)
      assert (R0b : (rcv =? 0) = false) by (apply Z.eqb_neq; exact R0). clear R0.
      rewrite KE. cbn [negb]. clear DC4.
      try rewrite R0b in DLc4.   (* the Z.eqb_spec destruct may already have put false there *)
      (* + 0x2dc: li a1,-1 ; mv a0,s0 ; jal dsl_ser_u32 *)
      zstep. zstep. zstep. u32r_kiu (SPF + -48) 0x2e8. u32g_kiu 4294967295.
      kepi_kiu SPF. kfin_kiu.
      cbn [DslZlib.ser_window]. change Z_OK with 0. rewrite R0b.
      cbn [andb].
      match goal with H : rw_cells psegs _ A [C8 (Z_to_bv 64 (fnv64 _)); _; _] |- _ => rewrite <- !app_assoc in H; exact H end.
  Qed.

  (** THE WHOLE K_INF PATH: dsl_serialize(4, p, n, &S) from its entry to its return (r2 plain P_serkinf.p_dsl_ser_kinf_spec's
      twin): S gets ZSerPub.ser_inf_pub n z ist *)
  Lemma kiu_spec : forall (SPF lo ab A pv n S : Z) (st : PState) (LB : list block) (L : N -> option block) (HA : Z -> option Z)
      (z : zstrm) (ist : inflate_state) (s : list Z) (m : mem) (errv : word) (junk : list byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegs m -> stk psegs m lo SPF -> ATOP <= lo -> lo + 16384 + 64 <= SPF -> SPF mod 16 = 0 -> SPF + 1200 <= ab -> ab <= 2^47 ->
    bv_unsigned x1 mod 2 = 0 -> x4 = Z_to_bv 64 RATP -> frm0 fc ->
    A mod 8 = 0 -> SPF <= A -> A + 20 <= SPF + 448 -> scells m A s ->
    srep_inf m L HA pv z ist -> RHEAP st LB m -> rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab ->
    0 < pv -> pv mod 8 = 0 -> rclient_range LB (SPF + -48) pv ZSTRM_SIZE' -> (forall b blk, In b (inf_blks ist) -> L b = Some blk -> In blk LB) ->
    (forall a, fp_strm pv a \/ fp_blks L (inf_blks ist) a -> 0 <= a < lo) ->
    zsrep m pv S z -> 0 <= n < 2^64 ->
    rw_cells psegs m SERWIN [CB (Z.to_nat 32768) junk] ->
    (pv + 112 <= SERWIN \/ SERWIN + 32768 <= pv) -> (forall a, fp_blks L (inf_blks ist) a -> ~ (SERWIN <= a < SERWIN + 32768)) ->
    is_whave ist <= 32768 ->
    evt psegs (kinf_post x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 F x1 SPF lo ab A LB st L HA pv z ist s
                 (ZSerPub.ser_inf_pub n z ist) m)
      (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 4) (Z_to_bv 64 pv) (Z_to_bv 64 n) (Z_to_bv 64 A) x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 KIU_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros MI ST CE LOSP A16 AB ABB RA TP FRM A8 ASP AV SC SREP HP ERR AUX P0 P8 PCR PBL FPLO ZS NR SW PSW STW WH32.
    pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (ERRLO : RERRNO + 4 <= lo) by (unfold RERRNO in *; lia).
    assert (SWLO : SERWIN + 32768 <= lo) by (unfold SERWIN; lia).
    assert (PVLO : pv + 112 <= lo)
      by (pose proof (FPLO (pv + 111) ltac:(left; unfold fp_strm; change (Z.of_N DslZlib.SIZEOF_z_stream) with 112; lia)); lia).
    subst x4.
    eapply kiu_s1; [exact MI| exact ST| exact CE| exact LOSP| exact A16| lia| exact RA| exact A8| exact ASP| exact AV| exact SC
                   | exact P0| exact P8| exact PVLO| exact ZS| exact NR|].
    intros m1 y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 j4 j3 j4' MI1 ST1 FR1 SC1 MU1 WM1.
    assert (SREP1 : srep_inf m1 L HA pv z ist)
      by (eapply srep_inf_frame; [exact SREP|]; intros a Ha; pose proof (FPLO a Ha) as Hal; apply MU1; rewrite wa_unsigned by lia; cbn; lia).
    assert (HP1 : RHEAP st LB m1)
      by (eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU1| exact WM1|];
          apply Forall_forall; intros iv Hiv; repeat (destruct Hiv as [<-|Hiv]; [left; cbn; lia|]); destruct Hiv).
    assert (ERR1 : rw_cells psegs m1 RERRNO [C4 errv])
      by (eapply rw_cells_transport; [exact ERR| exact MU1| exact WM1| cbn; lia]).
    assert (AUX1 : rauxv_ok m1 ab)
      by (eapply rauxv_ok_frame; [exact AUX| exact MU1| exact WM1|];
          apply Forall_forall; intros iv Hiv; repeat (destruct Hiv as [<-|Hiv]; [cbn; unfold RAUXV_CELL in *; lia|]); destruct Hiv).
    assert (SW1 : rw_cells psegs m1 SERWIN [CB (Z.to_nat 32768) junk])
      by (eapply rw_cells_transport; [exact SW| exact MU1| exact WM1| cbn; unfold SERWIN in *; lia]).
    assert (PRA : rpres LB SPF (kinf_X SPF lo A) m m1)
      by (eapply rpres_of_munch_kiu; [exact MU1| exact WM1|]; intros a Ha NX; unfold kinf_X in NX; cbn [outside];
          repeat split; try exact I; intros HH; apply NX; lia).
    eapply evt_mono.
    { eapply (kiu_tail SPF lo ab A pv st LB L HA z ist).
      1: exact MI1. 1: exact ST1. 1: exact CE. 1: exact LOSP. 1: exact A16. 1: exact AB. 1: exact ABB. 1: exact FRM. 1: exact RA.
      1: exact A8. 1: exact ASP. 1: exact AV. 1: exact FR1. 1: exact SC1.
      1: exact SREP1. 1: exact HP1. 1: exact ERR1. 1: exact AUX1.
      1: exact P0. 1: exact P8. 1: exact PCR. 1: exact PBL. 1: exact FPLO.
      1: exact SW1. 1: exact PSW. 1: exact STW. 1: exact WH32. 1: exact PRA. }
    intros ms' HK. unfold kinf_post in HK |- *. unfold ZSerPub.ser_inf_pub.
    cbv delta [DslBytes.byte] in HK |- *. rewrite <- ?app_assoc in HK. rewrite <- ?app_assoc. exact HK.
  Qed.
End KIU2.
