(*                      (                          ;                     ; header D17b/DU/Tr2/Sp/SerKindsU.v          by
                ): THE K_DEF WALK of r2 UBSan dsl_serialize (dsl.c         ), tree path D17b/DU/Tr2/Sp/U_serdefW.v, module
   OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.U_serdefW. Its theorem kd_spec is what the glue ser_def_U
   (SerKindsU.ser_def_U_stmt;              ) applies once, closing with SerFrameU.minvc_close_serU / presP_ser_closeU.
   r2 UBSan code walked (symbol + offset, r2 pin            ): dsl_serialize+0x0 .. +0x30 (48-byte frame, saves ra s0 s1 s2;
   kind 3 -> +0x15c); +0x15c .. +0x214 (sp+8 / +4 / +0 zeroed; tag 'D' by dsl_ser_bytes; n; UBSan null / alignment checks on p
   (trap at +0x304 not reached); total_in, total_out, adler as two dsl_ser_u32 each; data_type as lw + srai 31; msg by
   dsl_ser_str); +0x214 .. +0x268 deflatePending(p, sp+8, sp+4) (rc lo / sign, pending, bits lo / sign); +0x268 .. +0x290
   deflateBound(p, 0) (lo / hi); +0x290 .. +0x2e4 deflateGetDictionary(p, ser_win, sp) (rc != 0 -> +0x2dc ser_u32(-1);
   rc = 0 -> ser_u32 len, dsl_ser_bytes(S, ser_win, len) at +0x2cc); +0x2e8 a0 := 0; epilogue +0x2ec .. +0x300.
   Segments: kd_head0 (entry .. +0x18c), kd_head1 (+0x18c .. +0x214), kd_pend, kd_bound, kd_win; kd_spec composes them.
   Callees: H_serbytes / H_seru32 / H_serstr (built,    ); the zlib calls as the      contracts ZdStmtDU.deflatePending_stmtU,
   deflateBound_stmtU, ZdStmt2DU.deflateGetDictionary_stmtU (Section hypotheses); ser_win's cells SerWinU.ser_win_freeU;
   the model words SerStreamU (pending14_pend_cell / _bits_cell, ser_window_ok / _fail).
   11-15 sources (    local copies, names suffixed or as noted): D17b/DU/Sp/H_serkd1.v kd_s1 l.37-114 (the head's tactic
   script, re-walked on the r2 code); D17b/DU/Sp/H_serkdK.v l.40-126 (xkd, sc_exactd, maccd, u32d, w32d, i64fd, u64fd, m32d,
   schd, i64d, u64d, u32gd); D17b/DU/Sp/H_serkinfB.v l.95 (msg_fold -> msg_fold_kd); D17b/DU/Sp/U_serraw.v l.85
   (to_bytes_unsigned_sr -> to_bytes_unsigned_kd). New: maccd3 / u32w (three-interval footprint), fr_split / fr_merge,
   zsrep_xport, ser_zhead_split, kd_out1r, kd_post. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require Import DslBytes.   (* first: its [byte] (= Z) must not shadow BvBase.byte *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslState DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZApiMisc DeflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec Require ZSerPub.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Bytes Frame Step.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpVm USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import H_fold H_serbytes H_seru32 H_serstr H_serkit U_zmsgstr.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZRepU ZdStmtDU ZdStmt2DU SerStreamU SerWinU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(* ---- KDkit ---- *)


(** 11-15 D17b/DU/Sp/U_serraw.v l.85 (A26.to_bytes_unsigned, restated;    ) *)
Lemma to_bytes_unsigned_kd : forall l, Forall (fun b => 0 <= b < 256) l -> map bv_unsigned (to_bytes l) = l.
Proof.
  intros l FB. unfold to_bytes. rewrite map_map. induction FB as [|x l Hx FB IH]; cbn; [reflexivity|]. f_equal; [| exact IH].
  apply unsigned_lit8. exact Hx.
Qed.

(** 11-15 D17b/DU/Sp/H_serkinfB.v l.95 msg_fold (   ): strm->msg's string as dsl_ser_str writes it is the model's ser_msg *)
Lemma msg_fold_kd : forall m z ma, mem_inv psegs m -> zmsgU (zs_msg z) = Some ma ->
  DslState.ser_str (if ma =? 0 then None else Some (map bv_unsigned (to_bytes (zmsg (zs_msg z))))) = DslZlib.ser_msg z.
Proof.
  intros m z ma MI ZM. unfold DslZlib.ser_msg. destruct (Z.eq_dec ma 0) as [EM|NM].
  - pose proof (proj1 (zmsgU_null _ _ ZM) EM) as EN. rewrite EN, EM. reflexivity.
  - replace (ma =? 0) with false by (symmetry; apply Z.eqb_neq; exact NM).
    replace (zs_msg z =? MSG_NULL) with false
      by (symmetry; apply Z.eqb_neq; intros X; exact (NM (proj2 (zmsgU_null _ _ ZM) X))).
    pose proof (zmsgU_str m _ ma MI ZM NM) as (_ & _ & _ & _ & _ & EFB).
    rewrite (to_bytes_unsigned_kd _ EFB). reflexivity.
Qed.

(** the walk kit: 11-15 D17b/DU/Sp/H_serkdK.v l.40-92 (xkd, sc_exactd, maccd, u32d, w32d, i64fd, u64fd),     copies *)
Ltac xkd mo mn MU WM :=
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
  end.
Ltac sc_exactd := match goal with H : rw_cells psegs _ _ [C8 (Z_to_bv 64 (fnv64 _)); _; _] |- _ => exact H end.
Ltac maccd MU WM :=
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
Ltac u32d SP off :=
  eapply evt_cut;
  [ eapply (dsl_ser_u32_spec SP); [assumption| eassumption| lia| assumption| reflexivity| assumption| assumption| assumption| lia| sc_exactd] |];
  let ms := fresh "ms" in let PO := fresh "PO" in let mN := fresh "mk" in let MUn := fresh "MU" in let WMn := fresh "WM" in
  let MIn := fresh "MI" in let STn := fresh "ST" in let SCn := fresh "SC" in
  intros ms PO; destruct PO as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & mN & -> & MUn & WMn & MIn & STn & SCn);
  unfold scells in SCn;
  rewrite (ret_pc_even (addr! (AddrU.f_dsl_serialize + off))) by (cbn; lia);
  match type of MUn with munch _ ?mo _ => xkd mo mN MUn WMn end;
  maccd MUn WMn.
Ltac w32d := match goal with H : rw_cells psegs _ _ [C8 (Z_to_bv 64 (fnv64 _)); _; _] |- _ =>
               first [rewrite lw_lo in H| rewrite ld_lo in H| rewrite Z.add_0_r, ser_u32_swrap in H] end.
Ltac i64fd t := match goal with H : rw_cells psegs _ _ [C8 (Z_to_bv 64 (fnv64 _)); _; _] |- _ =>
                  rewrite <- app_assoc in H; rewrite (i64_words t) in H by lia end.
Ltac u64fd x := match goal with H : rw_cells psegs _ _ [C8 (Z_to_bv 64 (fnv64 _)); _; _] |- _ =>
                  rewrite <- app_assoc in H; rewrite (u64_words x) in H by lia end.
(** 11-15 H_serkdK.v l.94-126 (m32d, schd, i64d, u64d, u32gd),     copies: the word equalities by arithmetic mod 2^32, whatever
    zstep's normal form (r2: the n word stays [Z.land n ones64], a ranged ld's low word is [bv_swrap 32 (x + 0)]) *)
Ltac m32d :=
  apply ser_u32_mod;
  unfold sx32, bv_signed, bv_swrap, bv_wrap, bv_half_modulus, bv_modulus;
  rewrite ?Z_to_bv_unsigned; unfold bv_wrap, bv_modulus;
  change (2 ^ Z.of_N 64) with 18446744073709551616; change (2 ^ Z.of_N 32) with 4294967296;
  change (Z.div 18446744073709551616 2) with 9223372036854775808; change (Z.div 4294967296 2) with 2147483648;
  change 18446744073709551615 with (Z.ones 64); rewrite ?Z.land_ones by lia;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2^16) with 65536; change (2^31) with 2147483648; change (2^32) with 4294967296; change (2^64) with 18446744073709551616;
  Z.div_mod_to_equations; lia.
Ltac schd H := match goal with X : rw_cells psegs _ _ [C8 (Z_to_bv 64 (fnv64 _)); _; _] |- _ => let Y := fresh in rename X into H end.
Ltac i64d t := let H := fresh "SCx" in schd H;
  match type of H with context [(?p ++ DslState.ser_u32 ?a) ++ DslState.ser_u32 ?b] =>
    rewrite <- (app_assoc p (DslState.ser_u32 a) (DslState.ser_u32 b)) in H;
    replace (DslState.ser_u32 a ++ DslState.ser_u32 b) with (DslState.ser_i64 t) in H
      by (rewrite (ser_i64_split t) by lia; destruct (Z.ltb_spec t 0); f_equal; m32d) end.
Ltac u64d x := let H := fresh "SCx" in schd H;
  match type of H with context [(?p ++ DslState.ser_u32 ?a) ++ DslState.ser_u32 ?b] =>
    rewrite <- (app_assoc p (DslState.ser_u32 a) (DslState.ser_u32 b)) in H;
    replace (DslState.ser_u32 a ++ DslState.ser_u32 b) with (DslState.ser_u64 x) in H
      by (rewrite ser_u64_split; f_equal; m32d) end.
Ltac u32gd x := let H := fresh "SCx" in schd H;
  match type of H with context [?p ++ DslState.ser_u32 ?a] =>
    replace (DslState.ser_u32 a) with (DslState.ser_u32 x) in H by m32d end.


(* ---- KDh ---- *)


(** what kd_head1 appends: the z_stream counters, data_type, msg (ZSerPub.ser_zhead past the tag and n) *)
Definition kd_out1r (z : zstrm) : list Z :=
  DslState.ser_u64 (zs_total_in z) ++ DslState.ser_u64 (zs_total_out z) ++ DslState.ser_u64 (zs_adler z)
  ++ DslState.ser_i64 (zs_data_type z) ++ DslZlib.ser_msg z.

Lemma ser_zhead_split : forall n z, ZSerPub.ser_zhead 68 n z = (DslState.ser_tag 68 ++ DslState.ser_u32 n) ++ kd_out1r z.
Proof. intros n z. unfold ZSerPub.ser_zhead, kd_out1r. rewrite <- !app_assoc. reflexivity. Qed.

Section KDH.
  Context {rc : runConstT}.

  (** segment 0: prologue, dispatch (kind 3), the three zeroed words, tag 'D', n *)
  Lemma kd_head0 : forall (Q : machine_state -> Prop) (SPF lo A pv n : Z) (s : list Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegs m -> stk psegs m lo SPF -> ATOP <= lo -> lo + 16384 + 48 <= SPF -> SPF mod 16 = 0 -> SPF + 1200 <= 2^47 ->
    bv_unsigned x1 mod 2 = 0 ->
    A mod 8 = 0 -> SPF <= A -> A + 20 <= SPF + 448 -> scells m A s ->
    (forall (m' : mem) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 : word) (j3 : list byte),
       mem_inv psegs m' -> stk psegs m' lo (SPF + -48) ->
       rw_cells psegs m' (SPF + -48) [C4 z64; C4 z64; C4 z64; CB 3 j3; C1 (Z_to_bv 8 68); C8 x18; C8 x9; C8 x8; C8 x1] ->
       scells m' A (s ++ DslState.ser_tag 68 ++ DslState.ser_u32 n) -> munch [(lo, SPF); (A, A + 20)] m m' -> wmono psegs m m' ->
       evt psegs Q
         (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_dsl_serialize + 0x18c))) (Z_to_bv 64 (SPF + -48)) x3 x4 y5 y6 y7 (Z_to_bv 64 A) (Z_to_bv 64 pv)
                  (Z_to_bv 64 A) y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 n) x19 x20
                  x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 (addr! (AddrU.f_dsl_serialize + 0x18c))) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 3) (Z_to_bv 64 pv) (Z_to_bv 64 n) (Z_to_bv 64 A) x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_DSL_SERIALIZE) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros MI ST CE LOSP A16 SPH RA A8 ASP AV SC K.
    unfold scells in SC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof (munch_refl [(lo, SPF); (A, A + 20)] m) as MUA. pose proof (wmono_refl psegs m) as WMA.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (AL48 : (SPF + -48) mod 16 = 0) by (clear - A16; Z.div_mod_to_equations; lia).
    assert (A0 : 0 < A) by lia. assert (AB64 : A + 24 <= 2^64) by lia.
    unfold P_DSL_SERIALIZE.
    (* prologue: addi sp,-48 ; sd ra s0 s1 s2 *)
    zstep. carve_frame 48%nat ST. zstep. zstep. zstep. zstep.
    (* mv s0,a3 ; mv s2,a2 ; addi a2,a0,-1 ; li a3,2 ; mv s1,a1 ; bltu a2,a3 (not taken: kind 3) *)
    zstep. zstep. zstep. zstep. zstep. zstep. br_f B0. try clear B0.
    (* li a1,3 ; beq a0,a1 (taken) -> +0x15c *)
    zstep. zstep. br_t B0. try clear B0.
    (* sw zero,8(sp) ; sw zero,4(sp) ; sw zero,0(sp) ; li a0,68 ; sb a0,15(sp) ; addi a1,sp,15 ; li a2,1 ; mv a0,s0 ; jal dsl_ser_bytes *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    match goal with H : rw_cells psegs _ (SPF + -48) _ |- _ => rename H into FR0 end.
    pose proof (rw_cells_C1_bytes _ _ [C4 z64; C4 z64; C4 z64; CB 3 _] _ _ FR0) as TB.
    replace (SPF + -48 + Z.of_nat (cells_size [C4 z64; C4 z64; C4 z64; CB 3 _])) with (SPF + -33) in TB by (cbn; lia).
    eapply evt_cut.
    { eapply (dsl_ser_bytes_spec A (SPF + -33) 1 s [Z_to_bv 8 68]);
        [exact A8| exact A0| exact AB64| exact TB| lia| reflexivity| lia| assumption| sc_exactd]. }
    intros ms1 PO1. destruct PO1 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & mq1 & -> & MU1 & WM1 & MI1 & SC1). unfold scells in SC1.
    replace (map bv_unsigned [Z_to_bv 8 68]) with (DslState.ser_tag 68) in SC1 by reflexivity.
    rewrite (ret_pc_even (addr! (AddrU.f_dsl_serialize + 0x180))) by (cbn; lia).
    clear TB.
    match type of MU1 with munch _ ?mo _ => xkd mo mq1 MU1 WM1 end. maccd MU1 WM1.
    (* n: sext.w a1,s2 ; mv a0,s0 ; jal dsl_ser_u32 *)
    zstep. zstep. zstep. u32d (SPF + -48) 0x18c. u32gd n.
    match goal with H : rw_cells psegs _ (SPF + -48) _ |- _ => rename H into FR1 end.
    eapply K; [eassumption| eassumption| exact FR1| | eassumption| eassumption].
    unfold scells. rewrite <- !app_assoc in SCx. exact SCx.
  Qed.

  (** segment 1: the UBSan null / alignment checks on p, total_in, total_out, adler, data_type, msg *)
  Lemma kd_head1 : forall (Q : machine_state -> Prop) (SPF lo A pv n S : Z) (z : zstrm) (s : list Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (j3 : list byte) (r1 r8 r9 r18 : word)
      (x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegs m -> stk psegs m lo (SPF + -48) -> ATOP <= lo -> lo + 16384 + 48 <= SPF -> SPF mod 16 = 0 -> SPF + 1200 <= 2^47 ->
    A mod 8 = 0 -> SPF <= A -> A + 20 <= SPF + 448 -> scells m A s ->
    rw_cells psegs m (SPF + -48) [C4 z64; C4 z64; C4 z64; CB 3 j3; C1 (Z_to_bv 8 68); C8 r18; C8 r9; C8 r8; C8 r1] ->
    pv + 112 <= lo -> zsrep m pv S z ->
    (forall (m' : mem) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 : word),
       mem_inv psegs m' -> stk psegs m' lo (SPF + -48) ->
       rw_cells psegs m' (SPF + -48) [C4 z64; C4 z64; C4 z64; CB 3 j3; C1 (Z_to_bv 8 68); C8 r18; C8 r9; C8 r8; C8 r1] ->
       scells m' A (s ++ kd_out1r z) -> munch [(lo, SPF); (A, A + 20)] m m' -> wmono psegs m m' ->
       evt psegs Q
         (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_dsl_serialize + 0x214))) (Z_to_bv 64 (SPF + -48)) x3 x4 y5 y6 y7 (Z_to_bv 64 A) (Z_to_bv 64 pv)
                  (Z_to_bv 64 A) y11 y12 y13 y14 y15 y16 y17 y18 x19 x20
                  x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
             F (Z_to_bv 64 (addr! (AddrU.f_dsl_serialize + 0x214))) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_dsl_serialize + 0x18c))) (Z_to_bv 64 (SPF + -48)) x3 x4 x5 x6 x7 (Z_to_bv 64 A) (Z_to_bv 64 pv)
               (Z_to_bv 64 A) x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 n) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrU.f_dsl_serialize + 0x18c))) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros MI ST CE LOSP A16 SPH A8 ASP AV SC FR PVLO ZS K.
    unfold scells in SC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof (munch_refl [(lo, SPF); (A, A + 20)] m) as MUA. pose proof (wmono_refl psegs m) as WMA.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (AL48 : (SPF + -48) mod 16 = 0) by (clear - A16; Z.div_mod_to_equations; lia).
    assert (A0 : 0 < A) by lia. assert (AB64 : A + 24 <= 2^64) by lia.
    destruct ZS as (Z_st & Z_za & Z_zf & Z_op & Z_ti & Z_to & Z_dt & Z_ad & (ma & ZMA & Z_msg) & _
                    & ZR_ti & ZR_to & ZR_ad & ZR_dt & P0 & P8 & PB).
    clear Z_st Z_za Z_zf Z_op.
    assert (MAR : 0 <= ma < lo).
    { destruct (Z.eq_dec ma 0) as [->|NM]; [lia|].
      pose proof (zmsgU_str m _ ma MI ZMA NM) as (_ & _ & _ & _ & EPR & _). lia. }
    (* beqz s1 ; andi a0,s1,7 ; bnez a0 (UBSan null / alignment checks on p) *)
    zstep. br_f B0. try clear B0.
    zstep. zstep. rewrite (land7_mod8 pv) by lia. br_f B0. try clear B0.
    (* total_in, total_out, adler: ld s2,off(s1) ; sext.w ; mv ; jal ; srai 32 ; mv ; jal *)
    zstep. zstep. zstep. zstep. u32d (SPF + -48) 0x1a8. zstep. zstep. zstep. u32d (SPF + -48) 0x1b4. u64d (zs_total_in z).
    zstep. zstep. zstep. zstep. u32d (SPF + -48) 0x1c4. zstep. zstep. zstep. u32d (SPF + -48) 0x1d0. u64d (zs_total_out z).
    zstep. zstep. zstep. zstep. u32d (SPF + -48) 0x1e0. zstep. zstep. zstep. u32d (SPF + -48) 0x1ec. u64d (zs_adler z).
    (* data_type: lw s2,88(s1) ; mv a0,s0 ; mv a1,s2 ; jal ; srai 31 ; mv ; jal *)
    zstep. zstep. zstep. zstep. u32d (SPF + -48) 0x1fc. zstep. zstep. zstep. u32d (SPF + -48) 0x208. i64d (zs_data_type z).
    (* msg: ld a1,48(s1) ; mv a0,s0 ; jal dsl_ser_str *)
    zstep. zstep. zstep.
    match goal with MIc : mem_inv psegs ?mc |- _ =>
    eapply evt_cut;
    [ eapply (dsl_ser_str_spec (SPF + -48) lo A ma _ (to_bytes (zmsg (zs_msg z))) (to_bytes (zmsg_slackU (zs_msg z))) mc);
      [exact MIc| eassumption| lia| exact AL48| reflexivity| exact A8| exact A0| exact AB64| lia| sc_exactd| lia| ] | ] end.
    { intros PN.
      match goal with MIc : mem_inv psegs ?mc |- bytes_at psegs ?mc _ _ /\ _ =>
        destruct (zmsgU_str mc (zs_msg z) ma MIc ZMA PN) as (ESTR & ENONUL & ESL & ELEN & EPR & EFB) end.
      split; [exact ESTR|]. split; [exact ENONUL|]. rewrite ESL.
      split; [pose proof (Z.mod_pos_bound (- (ma + Z.of_nat (length (to_bytes (zmsg (zs_msg z)))) + 1)) 8 ltac:(lia)); cbn; lia|].
      split; lia. }
    intros msg' POm. destruct POm as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & mqm & -> & MUm & WMm & MIm & STm & SCm).
    unfold scells in SCm. rewrite (msg_fold_kd mqm z ma MIm ZMA) in SCm.
    rewrite (ret_pc_even (addr! (AddrU.f_dsl_serialize + 0x214))) by (cbn; lia).
    match type of MUm with munch _ ?mo _ => xkd mo mqm MUm WMm end. maccd MUm WMm.
    match goal with H : rw_cells psegs _ (SPF + -48) _ |- _ => rename H into FR1 end.
    eapply K; [eassumption| eassumption| exact FR1| | eassumption| eassumption].
    unfold scells, kd_out1r. rewrite <- !app_assoc in SCm. exact SCm.
  Qed.
End KDH.

(* ---- KDp ---- *)


(** the 48-byte frame in four pieces and back *)
Lemma fr_split : forall (m : mem) X (a b c : word) (j : list byte) (t : bv 8) (p q r u : word),
  rw_cells psegs m X [C4 a; C4 b; C4 c; CB 3 j; C1 t; C8 p; C8 q; C8 r; C8 u] ->
  rw_cells psegs m X [C4 a] /\ rw_cells psegs m (X + 4) [C4 b] /\ rw_cells psegs m (X + 8) [C4 c]
  /\ rw_cells psegs m (X + 12) [CB 3 j; C1 t; C8 p; C8 q; C8 r; C8 u].
Proof.
  intros m X a b c j t p q r u H.
  apply (proj1 (rw_cells_app psegs m X [C4 a] _)) in H. destruct H as [H1 H].
  apply (proj1 (rw_cells_app psegs m _ [C4 b] _)) in H. destruct H as [H2 H].
  apply (proj1 (rw_cells_app psegs m _ [C4 c] _)) in H. destruct H as [H3 H4].
  cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H2, H3, H4.
  replace (X + 4 + 4) with (X + 8) in H3 by lia. replace (X + 4 + 4 + 4) with (X + 12) in H4 by lia.
  split; [exact H1|]. split; [exact H2|]. split; [exact H3| exact H4].
Qed.

Lemma fr_merge : forall (m : mem) X (a b c : word) (j : list byte) (t : bv 8) (p q r u : word),
  rw_cells psegs m X [C4 a] -> rw_cells psegs m (X + 4) [C4 b] -> rw_cells psegs m (X + 8) [C4 c] ->
  rw_cells psegs m (X + 12) [CB 3 j; C1 t; C8 p; C8 q; C8 r; C8 u] ->
  rw_cells psegs m X [C4 a; C4 b; C4 c; CB 3 j; C1 t; C8 p; C8 q; C8 r; C8 u].
Proof.
  intros m X a b c j t p q r u H1 H2 H3 H4.
  apply (proj2 (rw_cells_app psegs m X [C4 a] _)). split; [exact H1|].
  apply (proj2 (rw_cells_app psegs m _ [C4 b] _)). cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. split; [exact H2|].
  apply (proj2 (rw_cells_app psegs m _ [C4 c] _)). cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
  replace (X + 4 + 4) with (X + 8) by lia. replace (X + 8 + 4) with (X + 12) by lia. split; [exact H3| exact H4].
Qed.

Section KDP.
  Context {rc : runConstT}.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable trep : mem -> DslZlib.zt -> list block -> (Z -> option Z) -> Prop.
  Hypothesis ZP : deflatePending_stmtU srep_def.
  Hypothesis ZB : deflateBound_stmtU srep_def trep.

  (** deflatePending(p, sp+8, sp+4); its three values through dsl_ser_u32 (= ZSerPub.ser_pending) *)
  Lemma kd_pend : forall (Q : machine_state -> Prop) (SPF lo A pv : Z) (L : N -> option block) (HA : Z -> option Z) (d : DS)
      (z : zstrm) (ds : deflate_state) (prc pend bits : Z) (s : list Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (j3 : list byte) (r1 r8 r9 r18 : word)
      (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    deflatePending14_m ds = (prc, pend, bits) ->
    srep_def m L HA pv z ds -> (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> 0 <= a < lo /\ (a < AddrU.img_lo \/ AddrU.img_hi <= a)) ->
    mem_inv psegs m -> stk psegs m lo (SPF + -48) -> ATOP <= lo -> lo + 16384 + 48 <= SPF -> SPF mod 16 = 0 -> SPF + 1200 <= 2^47 ->
    frm0 fc -> A mod 8 = 0 -> SPF <= A -> A + 20 <= SPF + 448 -> scells m A s ->
    rw_cells psegs m (SPF + -48) [C4 z64; C4 z64; C4 z64; CB 3 j3; C1 (Z_to_bv 8 68); C8 r18; C8 r9; C8 r8; C8 r1] ->
    (forall (m' : mem) (fc' : bv 32) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 : word),
       frm0 fc' -> mem_inv psegs m' -> stk psegs m' lo (SPF + -48) ->
       rw_cells psegs m' (SPF + -48) [C4 z64; C4 (Z_to_bv 64 bits); C4 (Z_to_bv 64 pend); CB 3 j3; C1 (Z_to_bv 8 68); C8 r18; C8 r9; C8 r8; C8 r1] ->
       scells m' A (s ++ ZSerPub.ser_pending (prc, pend, bits)) -> munch [(lo, SPF); (A, A + 20)] m m' -> wmono psegs m m' ->
       evt psegs Q
         (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_dsl_serialize + 0x268))) (Z_to_bv 64 (SPF + -48)) x3 x4 y5 y6 y7 (Z_to_bv 64 A) (Z_to_bv 64 pv)
                  (Z_to_bv 64 A) y11 y12 y13 y14 y15 y16 y17 y18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
             F (Z_to_bv 64 (addr! (AddrU.f_dsl_serialize + 0x268))) fc' None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 (SPF + -48)) x3 x4 x5 x6 x7 (Z_to_bv 64 A) (Z_to_bv 64 pv) x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrU.f_dsl_serialize + 0x214))) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros EP SD FPLO MI ST CE LOSP A16 SPH FRM A8 ASP AV SC FR K.
    unfold scells in SC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof (munch_refl [(lo, SPF); (A, A + 20)] m) as MUA. pose proof (wmono_refl psegs m) as WMA.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (AL48 : (SPF + -48) mod 16 = 0) by (clear - A16; Z.div_mod_to_equations; lia).
    assert (A0 : 0 < A) by lia. assert (AB64 : A + 24 <= 2^64) by lia.
    destruct (fr_split _ _ _ _ _ _ _ _ _ _ _ FR) as (FL & FB & FP & FT). clear FR.
    replace (SPF + -48 + 4) with (SPF + -44) in FB by lia. replace (SPF + -48 + 8) with (SPF + -40) in FP by lia.
    replace (SPF + -48 + 12) with (SPF + -36) in FT by lia.
    (* addi a1,sp,8 ; addi a2,sp,4 ; mv a0,s1 ; jal deflatePending *)
    zstep. zstep. zstep. zstep.
    eapply evt_cut.
    { eapply (ZP d L HA); [exact SD| exact MI| rewrite unsigned_lit by lia; exact ST| rewrite unsigned_lit by lia; unfold ZD_STACK_U; lia
                 | rewrite unsigned_lit by lia; exact AL48| reflexivity| exact FRM| exact FP| exact FB| lia| lia
                 | rewrite unsigned_lit by lia; lia| rewrite unsigned_lit by lia; lia| lia| ].
      intros a Ha. split; intros X; first [specialize (FPLO a (or_introl X)) | specialize (FPLO a (or_intror X))]; lia. }
    intros ms1 PO1. cbv beta in PO1. rewrite EP in PO1.
    destruct PO1 as (q0 & q1 & q2 & qa1 & qa2 & qa3 & qa4 & qa5 & qa6 & qa7 & q3 & q4 & q5 & q6 & fc1 & m1 & -> & FRM1 & RC & RP & RB
                     & MU1 & WM1 & MI1 & ST1 & CP & CBt).
    rewrite unsigned_lit in MU1, ST1 by lia.
    rewrite (pending14_pend_cell ds prc pend bits EP) in CP. rewrite (pending14_bits_cell ds prc pend bits EP) in CBt.
    rewrite (ret_pc_even (addr! (AddrU.f_dsl_serialize + 0x224))) by (cbn; lia).
    assert (SC1 : rw_cells psegs m1 A [C8 (Z_to_bv 64 (fnv64 (firstn (Z.to_nat 4194304) s))); C8 (Z_to_bv 64 (zlength (firstn (Z.to_nat 4194304) s)));
                                       C4 (Z_to_bv 64 (if zlength s <=? 4194304 then 0 else 1))])
      by (eapply rw_cells_transport; [exact SC| exact MU1| exact WM1| cbn; lia]).
    assert (FL1 : rw_cells psegs m1 (SPF + -48) [C4 z64]) by (eapply rw_cells_transport; [exact FL| exact MU1| exact WM1| cbn; lia]).
    assert (FT1 : rw_cells psegs m1 (SPF + -36) [CB 3 j3; C1 (Z_to_bv 8 68); C8 r18; C8 r9; C8 r8; C8 r1])
      by (eapply rw_cells_transport; [exact FT| exact MU1| exact WM1| cbn; lia]).
    clear SC FL FT FP FB MI ST. maccd MU1 WM1.
    (* rc: mv s2,a0 ; mv a0,s0 ; mv a1,s2 ; jal ; srai a1,s2,31 ; mv a0,s0 ; jal *)
    zstep. zstep. zstep. zstep. u32d (SPF + -48) 0x234. zstep. zstep. zstep. u32d (SPF + -48) 0x240. i64d prc.
    (* pending: lw a1,8(sp) ; mv a0,s0 ; jal *)
    zstep. zstep. zstep. u32d (SPF + -48) 0x24c. u32gd pend.
    (* bits: lw s2,4(sp) ; mv a0,s0 ; mv a1,s2 ; jal ; srai a1,s2,31 ; mv a0,s0 ; jal *)
    zstep. zstep. zstep. zstep. u32d (SPF + -48) 0x25c. zstep. zstep. zstep. u32d (SPF + -48) 0x268. i64d bits.
    match goal with H : rw_cells psegs ?mm (SPF + -48) [C4 z64] |- _ => rename H into GL end.
    match goal with H : rw_cells psegs _ (SPF + -44) _ |- _ => rename H into GB end.
    match goal with H : rw_cells psegs _ (SPF + -40) _ |- _ => rename H into GP end.
    match goal with H : rw_cells psegs _ (SPF + -36) _ |- _ => rename H into GT end.
    eapply K; [eassumption| eassumption| eassumption| | | eassumption| eassumption].
    - apply fr_merge; [exact GL| replace (SPF + -48 + 4) with (SPF + -44) by lia; exact GB
                     | replace (SPF + -48 + 8) with (SPF + -40) by lia; exact GP| replace (SPF + -48 + 12) with (SPF + -36) by lia; exact GT].
    - unfold scells, ZSerPub.ser_pending. rewrite <- !app_assoc in SCx. exact SCx.
  Qed.

  (** deflateBound(p, 0); its u64 through dsl_ser_u32 twice *)
  Lemma kd_bound : forall (Q : machine_state -> Prop) (SPF lo A pv : Z) (L : N -> option block) (HA : Z -> option Z) (LA : list block)
      (t : DslZlib.zt) (d : DS) (z : zstrm) (ds : deflate_state) (s : list Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (j3 : list byte) (wb wp r1 r8 r9 r18 : word)
      (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    srep_def m L HA pv z ds -> trep m t LA HA ->
    (ds_gzhead ds <> 0 -> (forall l, gzh_name (hd_lookup (zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l)
                          /\ (forall l, gzh_comment (hd_lookup (zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l)) ->
    mem_inv psegs m -> stk psegs m lo (SPF + -48) -> ATOP <= lo -> lo + 16384 + 48 <= SPF -> SPF mod 16 = 0 -> SPF + 1200 <= 2^47 ->
    frm0 fc -> A mod 8 = 0 -> SPF <= A -> A + 20 <= SPF + 448 -> scells m A s ->
    rw_cells psegs m (SPF + -48) [C4 z64; C4 wb; C4 wp; CB 3 j3; C1 (Z_to_bv 8 68); C8 r18; C8 r9; C8 r8; C8 r1] ->
    (forall (m' : mem) (fc' : bv 32) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 : word),
       frm0 fc' -> mem_inv psegs m' -> stk psegs m' lo (SPF + -48) ->
       rw_cells psegs m' (SPF + -48) [C4 z64; C4 wb; C4 wp; CB 3 j3; C1 (Z_to_bv 8 68); C8 r18; C8 r9; C8 r8; C8 r1] ->
       scells m' A (s ++ DslState.ser_u64 (deflateBound_gm (hd_lookup (zt_heads t) (ds_gzhead ds)) ds 0)) ->
       munch [(lo, SPF); (A, A + 20)] m m' -> wmono psegs m m' ->
       evt psegs Q
         (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_dsl_serialize + 0x290))) (Z_to_bv 64 (SPF + -48)) x3 x4 y5 y6 y7 (Z_to_bv 64 A) (Z_to_bv 64 pv)
                  (Z_to_bv 64 A) y11 y12 y13 y14 y15 y16 y17 y18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
             F (Z_to_bv 64 (addr! (AddrU.f_dsl_serialize + 0x290))) fc' None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 (SPF + -48)) x3 x4 x5 x6 x7 (Z_to_bv 64 A) (Z_to_bv 64 pv) x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrU.f_dsl_serialize + 0x268))) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SD TR GZN MI ST CE LOSP A16 SPH FRM A8 ASP AV SC FR K.
    unfold scells in SC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof (munch_refl [(lo, SPF); (A, A + 20)] m) as MUA. pose proof (wmono_refl psegs m) as WMA.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (AL48 : (SPF + -48) mod 16 = 0) by (clear - A16; Z.div_mod_to_equations; lia).
    assert (A0 : 0 < A) by lia. assert (AB64 : A + 24 <= 2^64) by lia.
    (* mv a0,s1 ; li a1,0 ; jal deflateBound *)
    zstep. zstep. zstep.
    eapply evt_cut.
    { eapply (ZB d L HA LA t); [exact SD| exact TR| exact GZN| exact MI| rewrite unsigned_lit by lia; exact ST
                              | rewrite unsigned_lit by lia; unfold ZD_STACK_U; lia| rewrite unsigned_lit by lia; exact AL48
                              | reflexivity| exact FRM| lia]. }
    intros ms1 PO1.
    destruct PO1 as (q0 & q1 & q2 & qa1 & qa2 & qa3 & qa4 & qa5 & qa6 & qa7 & q3 & q4 & q5 & q6 & fc1 & m1 & -> & FRM1 & RBD
                     & MU1 & WM1 & MI1 & ST1).
    rewrite unsigned_lit in MU1, ST1 by lia.
    rewrite (ret_pc_even (addr! (AddrU.f_dsl_serialize + 0x274))) by (cbn; lia).
    assert (SC1 : rw_cells psegs m1 A [C8 (Z_to_bv 64 (fnv64 (firstn (Z.to_nat 4194304) s))); C8 (Z_to_bv 64 (zlength (firstn (Z.to_nat 4194304) s)));
                                       C4 (Z_to_bv 64 (if zlength s <=? 4194304 then 0 else 1))])
      by (eapply rw_cells_transport; [exact SC| exact MU1| exact WM1| cbn; lia]).
    assert (FR1 : rw_cells psegs m1 (SPF + -48) [C4 z64; C4 wb; C4 wp; CB 3 j3; C1 (Z_to_bv 8 68); C8 r18; C8 r9; C8 r8; C8 r1])
      by (eapply rw_cells_transport; [exact FR| exact MU1| exact WM1| cbn; lia]).
    clear SC FR MI ST. maccd MU1 WM1.
    (* mv s2,a0 ; sext.w a1,a0 ; mv a0,s0 ; jal ; srai a1,s2,32 ; mv a0,s0 ; jal *)
    zstep. zstep. zstep. zstep. u32d (SPF + -48) 0x284. zstep. zstep. zstep. u32d (SPF + -48) 0x290.
    u64d (deflateBound_gm (hd_lookup (zt_heads t) (ds_gzhead ds)) ds 0).
    match goal with H : rw_cells psegs _ (SPF + -48) _ |- _ => rename H into GF end.
    eapply K; [eassumption| eassumption| eassumption| exact GF| | eassumption| eassumption].
    unfold scells. exact SCx.
  Qed.
End KDP.

(* ---- KDw ---- *)


(** maccd for a three-interval accumulator (the window segment's footprint includes ser_win) *)
Ltac maccd3 MU WM :=
  match type of MU with munch _ ?mo ?mn =>
  match goal with
  | MUA : munch [(?a, ?b); (?c, ?d); (?e, ?f)] ?m0 mo, WMA : wmono psegs ?m0 mo |- _ =>
      let T1 := fresh "MUA" in let T2 := fresh "WMA" in
      assert (T1 : munch [(a, b); (c, d); (e, f)] m0 mn)
        by (eapply munch_trans; [exact MUA| eapply munch_weaken; [| exact MU]]; unfold sub_fp; cbn [outside];
            intros ? HX; decompose [and] HX; repeat split; try exact I; lia);
      assert (T2 : wmono psegs m0 mn) by (eapply wmono_trans; [exact WMA| exact WM]);
      clear MUA WMA MU WM
  end end.
Ltac u32w SP off :=
  eapply evt_cut;
  [ eapply (dsl_ser_u32_spec SP); [assumption| eassumption| lia| assumption| reflexivity| assumption| assumption| assumption| lia| sc_exactd] |];
  let ms := fresh "ms" in let PO := fresh "PO" in let mN := fresh "mk" in let MUn := fresh "MU" in let WMn := fresh "WM" in
  let MIn := fresh "MI" in let STn := fresh "ST" in let SCn := fresh "SC" in
  intros ms PO; destruct PO as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & mN & -> & MUn & WMn & MIn & STn & SCn);
  unfold scells in SCn;
  rewrite (ret_pc_even (addr! (AddrU.f_dsl_serialize + off))) by (cbn; lia);
  match type of MUn with munch _ ?mo _ => xkd mo mN MUn WMn end;
  maccd3 MUn WMn.

Section KDW.
  Context {rc : runConstT}.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Hypothesis ZG : deflateGetDictionary_stmtU srep_def.

  Lemma kd_win : forall (Q : machine_state -> Prop) (SPF lo A pv : Z) (L : N -> option block) (HA : Z -> option Z)
      (z : zstrm) (ds : deflate_state) (s : list Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (j3 : list byte) (wb wp r1 r8 r9 r18 : word)
      (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    srep_def m L HA pv z ds -> (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> 0 <= a < lo /\ (a < AddrU.img_lo \/ AddrU.img_hi <= a)) ->
    stk_apart L pv ds lo (Z_to_bv 64 (SPF + -48)) -> ds_strstart ds + ds_lookahead ds <= ds_high_water ds ->
    AddrU.d_ser_win + 32768 <= lo ->
    mem_inv psegs m -> stk psegs m lo (SPF + -48) -> ATOP <= lo -> lo + 16384 + 48 <= SPF -> SPF mod 16 = 0 -> SPF + 1200 <= 2^47 ->
    frm0 fc -> bv_unsigned r1 mod 2 = 0 -> A mod 8 = 0 -> SPF <= A -> A + 20 <= SPF + 448 -> scells m A s ->
    rw_cells psegs m (SPF + -48) [C4 z64; C4 wb; C4 wp; CB 3 j3; C1 (Z_to_bv 8 68); C8 r18; C8 r9; C8 r8; C8 r1] ->
    (forall (m' : mem) (fc' : bv 32) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       frm0 fc' -> mem_inv psegs m' -> stk psegs m' lo SPF ->
       scells m' A (s ++ DslZlib.ser_window (deflateGetDictionary_m ds)) ->
       munch [(lo, SPF); (A, A + 20); (AddrU.d_ser_win, AddrU.d_ser_win + 32768)] m m' -> wmono psegs m m' ->
       evt psegs Q
         (MS (mkR r1 (Z_to_bv 64 SPF) x3 x4 y5 y6 y7 r8 r9 (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17 r18 x19 x20
                  x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
             F (ret_pc r1) fc' None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 (SPF + -48)) x3 x4 x5 x6 x7 (Z_to_bv 64 A) (Z_to_bv 64 pv) x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrU.f_dsl_serialize + 0x290))) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SD FPLO SAP WG SWLO MI ST CE LOSP A16 SPH FRM R1E A8 ASP AV SC FR K.
    unfold scells in SC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof (munch_refl [(lo, SPF); (A, A + 20); (AddrU.d_ser_win, AddrU.d_ser_win + 32768)] m) as MUA.
    pose proof (wmono_refl psegs m) as WMA.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (AL48 : (SPF + -48) mod 16 = 0) by (clear - A16; Z.div_mod_to_equations; lia).
    assert (A0 : 0 < A) by lia. assert (AB64 : A + 24 <= 2^64) by lia.
    destruct (fr_split _ _ _ _ _ _ _ _ _ _ _ FR) as (FL & FB & FP & FT). clear FR.
    replace (SPF + -48 + 4) with (SPF + -44) in FB by lia. replace (SPF + -48 + 8) with (SPF + -40) in FP by lia.
    replace (SPF + -48 + 12) with (SPF + -36) in FT by lia.
    destruct (ser_win_freeU m) as (jw & SW).
    destruct (deflateGetDictionary_m ds) as (rcv, dd) eqn:EG.
    (* auipc a0 ; addi a1,a0,1212 (ser_win) ; mv a2,sp ; mv a0,s1 ; jal deflateGetDictionary *)
    zstep. zstep. zstep. zstep. zstep.
    eapply evt_cut.
    { eapply (ZG L HA) with (dcap := 32768) (junk := jw);
        [exact SD| | exact SAP| exact SW| lia| lia| exact FL| lia| | rewrite unsigned_lit by lia; lia| | | exact WG].
      - split; [exact MI|]. rewrite unsigned_lit by lia. split; [exact ST|]. split; [unfold ZD_STACK_U; lia|].
        split; [exact AL48|]. split; [reflexivity| exact FRM].
      - rewrite unsigned_lit by lia. right. lia.
      - intros a Ha. split; intros X; first [specialize (FPLO a (or_introl X)) | specialize (FPLO a (or_intror X))]; lia.
      - right. lia. }
    intros ms1 PO1. cbv beta in PO1. rewrite EG in PO1.
    destruct PO1 as (q0 & q1 & q2 & qa1 & qa2 & qa3 & qa4 & qa5 & qa6 & qa7 & q3 & q4 & q5 & q6 & fc1 & m1 & -> & FRM1 & RCV
                     & MU1 & WM1 & MI1 & ST1 & (SD1 & LPC & DL & DB & (jw' & DC))).
    cbn [app] in MU1. rewrite unsigned_lit in MU1, ST1 by lia.
    rewrite (ret_pc_even (addr! (AddrU.f_dsl_serialize + 0x2a4))) by (cbn; lia).
    assert (SC1 : rw_cells psegs m1 A [C8 (Z_to_bv 64 (fnv64 (firstn (Z.to_nat 4194304) s))); C8 (Z_to_bv 64 (zlength (firstn (Z.to_nat 4194304) s)));
                                       C4 (Z_to_bv 64 (if zlength s <=? 4194304 then 0 else 1))])
      by (eapply rw_cells_transport; [exact SC| exact MU1| exact WM1| cbn; lia]).
    assert (FB1 : rw_cells psegs m1 (SPF + -44) [C4 wb]) by (eapply rw_cells_transport; [exact FB| exact MU1| exact WM1| cbn; lia]).
    assert (FP1 : rw_cells psegs m1 (SPF + -40) [C4 wp]) by (eapply rw_cells_transport; [exact FP| exact MU1| exact WM1| cbn; lia]).
    assert (FT1 : rw_cells psegs m1 (SPF + -36) [CB 3 j3; C1 (Z_to_bv 8 68); C8 r18; C8 r9; C8 r8; C8 r1])
      by (eapply rw_cells_transport; [exact FT| exact MU1| exact WM1| cbn; lia]).
    clear SC FB FP FT FL SW MI ST SD SD1. maccd3 MU1 WM1.
    (* keep the window's first cell only (the helpers' transports then see its size) *)
    pose proof (proj1 (proj1 (rw_cells_app psegs _ _ [CB (length dd) (to_bytes dd)] _) DC)) as DC1. clear DC.
    assert (DLn : Z.of_nat (length dd) <= 32768) by (unfold zlength in DL; lia).
    (* bnez a0,+0x2dc *)
    destruct (Z.eq_dec rcv 0) as [R0|RN].
    - (* rc = 0: the window *)
      subst rcv. replace (0 =? Z_OK) with true in LPC by reflexivity. cbv beta iota in LPC.
      zstep. br_f B0. try clear B0.
      (* lw a1,0(sp) ; lui a0,0x8 ; bltu a0,a1 (not taken: len <= 32768) *)
      zstep. zstep. zstep.
      assert (ZL0 : 0 <= zlength dd) by (unfold zlength; lia).
      rewrite (sx32_small (zlength dd)) by lia.
      br_f B0. try clear B0.
      (* mv a0,s0 ; jal dsl_ser_u32 *)
      zstep. zstep. u32w (SPF + -48) 0x2bc. u32gd (zlength dd).
      (* lwu a2,0(sp) ; auipc a0 ; addi a1,a0,1164 (ser_win) ; mv a0,s0 ; jal dsl_ser_bytes *)
      zstep. zstep. zstep. zstep. zstep.
      match goal with H : rw_cells psegs _ ?X [CB (length dd) (to_bytes dd)] |- _ => rename H into DCw end.
      pose proof (rw_cells_bytes_at psegs _ _ _ DCw) as DBA. cbn [cells_bytes cbytes] in DBA. rewrite app_nil_r in DBA.
      eapply evt_cut.
      { eapply (dsl_ser_bytes_spec A _ _ _ (to_bytes dd));
          [exact A8| exact A0| exact AB64| exact DBA| lia| | lia| assumption| sc_exactd].
        rewrite unsigned_lit by lia. rewrite Z.mod_small by lia.
        unfold to_bytes, zlength. rewrite length_map. reflexivity. }
      intros ms2 PO2. destruct PO2 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & m2 & -> & MU2 & WM2 & MI2 & SC2). unfold scells in SC2.
      rewrite (to_bytes_unsigned_kd dd DB) in SC2.
      rewrite (ret_pc_even (addr! (AddrU.f_dsl_serialize + 0x2d0))) by (cbn; lia).
      match type of MU2 with munch _ ?mo _ => xkd mo m2 MU2 WM2 end. maccd3 MU2 WM2.
      match goal with H : rw_cells psegs _ (SPF + -48) _ |- _ => rename H into GL end.
      match goal with H : rw_cells psegs _ (SPF + -44) _ |- _ => rename H into GB end.
      match goal with H : rw_cells psegs _ (SPF + -40) _ |- _ => rename H into GP end.
      match goal with H : rw_cells psegs _ (SPF + -36) _ |- _ => rename H into GT end.
      assert (GF : rw_cells psegs m2 (SPF + -48) [C4 (Z_to_bv 64 (zlength dd)); C4 wb; C4 wp; CB 3 j3; C1 (Z_to_bv 8 68); C8 r18; C8 r9; C8 r8; C8 r1])
        by (apply fr_merge; [exact GL| replace (SPF + -48 + 4) with (SPF + -44) by lia; exact GB
                           | replace (SPF + -48 + 8) with (SPF + -40) by lia; exact GP| replace (SPF + -48 + 12) with (SPF + -36) by lia; exact GT]).
      clear GL GB GP GT.
      match goal with H : stk psegs _ lo (SPF + -48) |- _ => rename H into GS end.
      (* j +0x2e8 ; li a0,0 ; ld ra s0 s1 s2 ; addi sp,48 ; ret *)
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame GF GS SPF. zstep.
      eapply K; [eassumption| eassumption| eassumption| | eassumption| eassumption].
      (* Prelim.zlength (the contract's) and ZIface.zlength (SerStreamU's) are the same body under two names *)
      unfold scells. rewrite (ser_window_ok 0 dd eq_refl ltac:(unfold ZIface.zlength, Prelim.zlength in *; lia)).
      rewrite <- !app_assoc in SC2. exact SC2.
    - (* rc != 0: -1 *)
      zstep.
      assert (W0 : bv_eqb (Z_to_bv 64 rcv) z64 = false).
      { unfold bv_eqb. rewrite Z_to_bv_unsigned. change (bv_unsigned z64) with 0. apply Z.eqb_neq.
        unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with 18446744073709551616. Z.div_mod_to_equations. lia. }
      lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => replace c with true by (rewrite W0; reflexivity) end.
      (* li a1,-1 ; mv a0,s0 ; jal dsl_ser_u32 *)
      zstep. zstep. zstep. u32w (SPF + -48) 0x2e8. u32gd 4294967295.
      match goal with H : rw_cells psegs _ (SPF + -48) _ |- _ => rename H into GL end.
      match goal with H : rw_cells psegs _ (SPF + -44) _ |- _ => rename H into GB end.
      match goal with H : rw_cells psegs _ (SPF + -40) _ |- _ => rename H into GP end.
      match goal with H : rw_cells psegs _ (SPF + -36) _ |- _ => rename H into GT end.
      match type of GL with rw_cells psegs ?mm _ [C4 ?w] =>
        assert (GF : rw_cells psegs mm (SPF + -48) [C4 w; C4 wb; C4 wp; CB 3 j3; C1 (Z_to_bv 8 68); C8 r18; C8 r9; C8 r8; C8 r1])
          by (apply fr_merge; [exact GL| replace (SPF + -48 + 4) with (SPF + -44) by lia; exact GB
                             | replace (SPF + -48 + 8) with (SPF + -40) by lia; exact GP| replace (SPF + -48 + 12) with (SPF + -36) by lia; exact GT]) end.
      clear GL GB GP GT.
      match goal with H : stk psegs _ lo (SPF + -48) |- _ => rename H into GS end.
      (* li a0,0 ; ld ra s0 s1 s2 ; addi sp,48 ; ret *)
      zstep. zstep. zstep. zstep. zstep. zstep. release_frame GF GS SPF. zstep.
      eapply K; [eassumption| eassumption| eassumption| | eassumption| eassumption].
      unfold scells. rewrite (ser_window_fail rcv dd (or_introl RN)). exact SCx.
  Qed.
End KDW.

(* ---- KDs ---- *)


(** the z_stream's cells ride across a footprint apart from [pv, pv + 112) *)
Lemma zsrep_xport : forall (m m' : mem) W pv S z, zsrep m pv S z -> munch W m m' -> wmono psegs m m' ->
  (forall A n, pv <= A -> A + n <= pv + 112 -> disjoint_from W A n) -> zsrep m' pv S z.
Proof.
  intros m m' W pv S z ZS MU WM DJ.
  destruct ZS as (Z1 & Z2 & Z3 & Z4 & Z5 & Z6 & Z7 & Z8 & (ma & ZMA & Z9) & (ni & ai & no & ao & rs & N1 & N2 & N3 & N4 & N5)
                  & R1 & R2 & R3 & R4 & P0 & P8 & PB).
  assert (T : forall A cs, rw_cells psegs m A cs -> pv <= A -> A + Z.of_nat (cells_size cs) <= pv + 112 -> rw_cells psegs m' A cs)
    by (intros A cs H H1 H2; eapply rw_cells_transport; [exact H| exact MU| exact WM| apply DJ; lia]).
  split; [apply T; [exact Z1| lia| cbn; lia]|]. split; [apply T; [exact Z2| lia| cbn; lia]|].
  split; [apply T; [exact Z3| lia| cbn; lia]|]. split; [apply T; [exact Z4| lia| cbn; lia]|].
  split; [apply T; [exact Z5| lia| cbn; lia]|]. split; [apply T; [exact Z6| lia| cbn; lia]|].
  split; [apply T; [exact Z7| lia| cbn; lia]|]. split; [apply T; [exact Z8| lia| cbn; lia]|].
  split; [exists ma; split; [exact ZMA| apply T; [exact Z9| lia| cbn; lia]]|].
  split.
  { exists ni, ai, no, ao, rs.
    split; [apply T; [exact N1| lia| cbn; lia]|]. split; [apply T; [exact N2| lia| cbn; lia]|].
    split; [apply T; [exact N3| lia| cbn; lia]|]. split; [apply T; [exact N4| lia| cbn; lia]| apply T; [exact N5| lia| cbn; lia]]. }
  exact (conj R1 (conj R2 (conj R3 (conj R4 (conj P0 (conj P8 PB)))))).
Qed.

(** the machine post of dsl_serialize on a K_DEF slot *)
Definition kd_post (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (F : bvmap 5 word) (SPF lo A : Z) (s out : list Z)
    (m : mem) : machine_state -> Prop :=
  fun ms' => exists (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (fc' : bv 32) (m' : mem),
    ms' = MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 y5 y6 y7 x8 x9 (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17 x18 x19 x20
                 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31) F (ret_pc x1) fc' None m' (seg_rom psegs)
    /\ frm0 fc' /\ mem_inv psegs m' /\ stk psegs m' lo SPF /\ scells m' A (s ++ out)
    /\ munch [(lo, SPF); (A, A + 20); (AddrU.d_ser_win, AddrU.d_ser_win + 32768)] m m' /\ wmono psegs m m'.

Section KDS.
  Context {rc : runConstT}.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable trep : mem -> DslZlib.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlib.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  (** srep_laws items 1 and 5 (SerKindsU.srep_laws) *)
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) -> srep_def m' L HA pv z ds.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  (** the three zlib contracts (ZdStmtDU.zd_libDU's zd_pending / zd_bound, ZdStmt2DU.zd_lib2DU's zd2_getdict) *)
  Hypothesis ZP : deflatePending_stmtU srep_def.
  Hypothesis ZB : deflateBound_stmtU srep_def trep.
  Hypothesis ZG : deflateGetDictionary_stmtU srep_def.

  Theorem kd_spec : forall (SPF lo A pv n S : Z) (L : N -> option block) (HA : Z -> option Z) (LA : list block) (t : DslZlib.zt) (d : DS)
      (z : zstrm) (ds : deflate_state) (s : list Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    (* the machine *)
    mem_inv psegs m -> stk psegs m lo SPF -> ATOP <= lo -> lo + 16384 + 48 <= SPF -> SPF mod 16 = 0 -> SPF + 1200 <= 2^47 ->
    bv_unsigned x1 mod 2 = 0 -> frm0 fc -> A mod 8 = 0 -> SPF <= A -> A + 20 <= SPF + 448 -> scells m A s ->
    (* the stream *)
    srep_def m L HA pv z ds -> zsrep m pv S z -> pv + 112 <= lo ->
    (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> 0 <= a < lo /\ (a < AddrU.img_lo \/ AddrU.img_hi <= a)) ->
    stk_apart L pv ds lo (Z_to_bv 64 (SPF + -48)) -> ds_strstart ds + ds_lookahead ds <= ds_high_water ds ->
    (* the header table (deflateBound) *)
    trep m t LA HA -> (forall a, tfp t LA HA a -> 0 <= a < lo) ->
    (ds_gzhead ds <> 0 -> (forall l, gzh_name (hd_lookup (zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l)
                          /\ (forall l, gzh_comment (hd_lookup (zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l)) ->
    (* ser_win *)
    AddrU.d_ser_win + 32768 <= lo ->
    evt psegs (kd_post x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 F SPF lo A s
                 (ZSerPub.ser_def_pub n z ds (hd_lookup (zt_heads t) (ds_gzhead ds))) m)
      (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 3) (Z_to_bv 64 pv) (Z_to_bv 64 n) (Z_to_bv 64 A) x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_DSL_SERIALIZE) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros MI ST CE LOSP A16 SPH RA FRM A8 ASP AV SC SD ZS PVLO FPLO SAP WG TR TFPLO GZN SWLO.
    pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    destruct (deflatePending14_m ds) as ((prc, pend), bits) eqn:EP.
    (* facts at a later memory, from a footprint in [(lo, SPF); (A, A + 20)] *)
    assert (KSD : forall m', munch [(lo, SPF); (A, A + 20)] m m' -> srep_def m' L HA pv z ds).
    { intros m' MU. eapply srep_def_frame; [exact SD|]. intros a Ha. specialize (FPLO a Ha).
      apply MU. rewrite wa_unsigned by lia. cbn [outside]. refine (conj _ (conj _ I)); lia. }
    assert (KTR : forall m', munch [(lo, SPF); (A, A + 20)] m m' -> trep m' t LA HA).
    { intros m' MU. eapply trep_frame; [exact TR|]. intros a Ha. specialize (TFPLO a Ha).
      apply MU. rewrite wa_unsigned by lia. cbn [outside]. refine (conj _ (conj _ I)); lia. }
    (* head 0 *)
    eapply (kd_head0 _ SPF lo A pv n s m F fc x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31);
      try eassumption.
    intros m1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 j3 MI1 ST1 FR1 SC1 MU1 WM1.
    (* head 1 *)
    assert (ZS1 : zsrep m1 pv S z) by (eapply zsrep_xport; [exact ZS| exact MU1| exact WM1| intros A' k H1 H2; cbn; lia]).
    eapply (kd_head1 _ SPF lo A pv n S z (s ++ DslState.ser_tag 68 ++ DslState.ser_u32 n) m1 F fc j3 x1 x8 x9 x18); try eassumption.
    intros m2 v5 v6 v7 v11 v12 v13 v14 v15 v16 v17 v18 v28 v29 v30 v31 MI2 ST2 FR2 SC2 MU2 WM2.
    assert (MU02 : munch [(lo, SPF); (A, A + 20)] m m2) by (eapply munch_trans; [exact MU1| exact MU2]).
    assert (WM02 : wmono psegs m m2) by (eapply wmono_trans; [exact WM1| exact WM2]).
    clear MU1 WM1 MU2 WM2.
    (* deflatePending *)
    eapply (kd_pend srep_def ZP _ SPF lo A pv L HA d z ds prc pend bits ((s ++ DslState.ser_tag 68 ++ DslState.ser_u32 n) ++ kd_out1r z)
              m2 F fc j3 x1 x8 x9 x18); try eassumption; [exact (KSD m2 MU02)|].
    intros m3 fc3 w5 w6 w7 w11 w12 w13 w14 w15 w16 w17 w18 w28 w29 w30 w31 FRM3 MI3 ST3 FR3 SC3 MU3 WM3.
    assert (MU03 : munch [(lo, SPF); (A, A + 20)] m m3) by (eapply munch_trans; [exact MU02| exact MU3]).
    assert (WM03 : wmono psegs m m3) by (eapply wmono_trans; [exact WM02| exact WM3]).
    clear MU02 WM02 MU3 WM3.
    (* deflateBound *)
    eapply (kd_bound srep_def trep ZB _ SPF lo A pv L HA LA t d z ds
              (((s ++ DslState.ser_tag 68 ++ DslState.ser_u32 n) ++ kd_out1r z) ++ ZSerPub.ser_pending (prc, pend, bits))
              m3 F fc3 j3 (Z_to_bv 64 bits) (Z_to_bv 64 pend) x1 x8 x9 x18); try eassumption; [exact (KSD m3 MU03)| exact (KTR m3 MU03)|].
    intros m4 fc4 u5 u6 u7 u11 u12 u13 u14 u15 u16 u17 u18 u28 u29 u30 u31 FRM4 MI4 ST4 FR4 SC4 MU4 WM4.
    assert (MU04 : munch [(lo, SPF); (A, A + 20)] m m4) by (eapply munch_trans; [exact MU03| exact MU4]).
    assert (WM04 : wmono psegs m m4) by (eapply wmono_trans; [exact WM03| exact WM4]).
    clear MU03 WM03 MU4 WM4.
    (* deflateGetDictionary, the window, the return *)
    eapply (kd_win srep_def ZG _ SPF lo A pv L HA z ds
              ((((s ++ DslState.ser_tag 68 ++ DslState.ser_u32 n) ++ kd_out1r z) ++ ZSerPub.ser_pending (prc, pend, bits))
                 ++ DslState.ser_u64 (deflateBound_gm (hd_lookup (zt_heads t) (ds_gzhead ds)) ds 0))
              m4 F fc4 j3 (Z_to_bv 64 bits) (Z_to_bv 64 pend) x1 x8 x9 x18); try eassumption; [exact (KSD m4 MU04)|].
    intros m5 fc5 e5 e6 e7 e11 e12 e13 e14 e15 e16 e17 e28 e29 e30 e31 FRM5 MI5 ST5 SC5 MU5 WM5.
    apply evt_done. unfold kd_post.
    exists e5, e6, e7, e11, e12, e13, e14, e15, e16, e17, e28, e29, e30, e31, fc5, m5.
    split; [reflexivity|]. split; [exact FRM5|]. split; [exact MI5|]. split; [exact ST5|].
    split.
    { unfold ZSerPub.ser_def_pub. rewrite EP, ser_zhead_split. unfold scells in SC5 |- *. rewrite <- !app_assoc in SC5 |- *. exact SC5. }
    split; [| eapply wmono_trans; [exact WM04| exact WM5]].
    eapply munch_trans; [| exact MU5]. eapply munch_weaken; [| exact MU04].
    unfold sub_fp. cbn [outside]. intros ? HX. decompose [and] HX. repeat split; try exact I; lia.
  Qed.
End KDS.
