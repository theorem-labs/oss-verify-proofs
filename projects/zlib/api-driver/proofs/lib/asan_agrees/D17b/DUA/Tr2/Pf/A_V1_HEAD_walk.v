(*                          (api r2         , ASan pin          =                            , lps         ;                 ,
             's row,    ): D17b/DUA/Tr2/Pf/A_V1_HEAD_walk.v, module OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf.A_V1_HEAD_walk:
   the WALK of row A_V1_HEAD (V_snap_stmtA of D17b/DUA/Tr2/Seg/A_V_stmts.v,              ,         ), as              's
   Tr2/Pf/A_V2_SUB0_walk: the r2 ASan walk of the      target_run+0x970 .. +0xa70, the port of the 11-15 walk
   D17b/DUA/Sp/A_tr_V4A.v (       , replay count 0) to the r2 ASan code (          's r2 vocabulary D17b/DUA/Tr2).
   The row's proof D17b/DUA/Tr2/Seg/A_V1_HEAD_proof.v (the port of 11-15 A_fr_V2A.v V_snapA l.1489 with snap_iterA /
   snap_loopA) imports it.
   r2 ASan code read for the walk (my                      , function offsets only; the 11-15 walk's code differs in):
   - the cell walker of the live count is a1 := s11 (= &V.h[0], `mv a1,s11` at +0x984; 11-15: `ld a1,536(s1)`), its end
     s9 (= &V.h[16]; 11-15: s10); the count loop is +0x988 .. +0x998 (11-15: +0x98c);
   - V is s10 (11-15: s11): V's counters at +0x99c, `mv a0,s10` before each dsl_vnote;
   - the digest line's stacked word: `add sp,sp,-16` (+0x9b4), `sd a0,0(sp)` (+0x9c0), jal dsl_vnote (+0x9c8, ra +0x9cc),
     `add sp,sp,16` (+0x9cc) (11-15 the same, ra +0x9d0);
   - the slot loop: s2 = i (`li s2,0` +0x9d0), s5 = &V.h[i] (`mv s5,s11` +0x9d4), head +0x9d8 (11-15 +0x9dc);
     S.h := the FNV basis LOADED from 536(s1) (`ld a1,536(s1)` +0x9e0, `sd a1,568(s1)` +0x9e4; 11-15: the register s6);
     dsl_serialize at +0x9fc (ra +0xa00, as 11-15);
   - from +0xa00 the code is the 11-15 code at the same offsets (ser=- line ra +0xa1c, `j +0xa64`; ser= line: S.h closed with
     the prime LOADED from 528(s1), ra +0xa64; the step +0xa64: s5 += 24, s2 += 1, `bne s5,s9` +0xa6c, `j target_run+0x56cc`);
   - strings (AddrA names by value, my                ): s3 = .str.27 (" trunc"), s4 = .str.28 (""), state line .str.32,
     ser=- line .str.33, ser= line .str.34 (the 11-15 names).
   No __asan_report site in the region (       row A_V1_HEAD): every load and store here is through s1, sp, s10, s5 or the
   walker a1 and has no shadow check compiled in.
   The register file [vsregsA] (A_SegBase.jregsA with sp free, the frame values as numbers; [jregsA_vs]) and the image-free
   helpers liveA_hit / liveA_count / liveA_count_range / obj_closeA / wz_modV / snez_liveA (11-15 names) are in the A_V rows'
   shared D17b/DUA/Tr2/Pf/A_Vchk_lib (mine,                  ). Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame ASpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import ASpPure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA DriverD DslPrimD DslRunD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require Import A_SegBase A_V_stmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require Import A_Vchk_lib.   (* the A_V rows' shared helpers *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint-form zstep / brF_t / brF_f *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (* as the 11-15 A_tr_V4A.v:34 *)

#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
Local Notation wz z := (Z_to_bv 64 z).

(* ==================================================================== *)
(** * Part 1. The r2 ASan walk of the      (target_run+0x970 .. +0xa70) *)
(* ==================================================================== *)

(** ** the     's r2 labels (target_run + offset; the 11-15 A_tr_V4A.v:36-42 names) *)
Definition A_TR_VSNL0 : Z := AddrA.f_target_run + 0x988.   (** the live count loop's head *)
Definition A_TR_VSNC : Z := AddrA.f_target_run + 0x99c.    (** after the count loop *)
Definition A_TR_VSNR : Z := AddrA.f_target_run + 0x9cc.    (** after the state line *)
Definition A_TR_VSNI : Z := AddrA.f_target_run + 0x9d8.    (** the slot loop's head *)
Definition A_TR_VSNS : Z := AddrA.f_target_run + 0xa00.    (** after the     's dsl_serialize *)
Definition A_TR_VSNU : Z := AddrA.f_target_run + 0xa1c.    (** after the ser=- line: j the step *)
Definition A_TR_VSNX : Z := AddrA.f_target_run + 0xa64.    (** the slot loop's step *)

(* the register file vsregsA / jregsA_vs and the helpers liveA_hit, liveA_count, liveA_count_range, obj_closeA, wz_modV,
   snez_liveA: D17b/DUA/Tr2/Pf/A_Vchk_lib (the A_V rows' shared copy,                  ) *)

Section TrV4.
  Context {rc : runConstT}.

  (** ** + 0x988: the live count over h: lw kind ; a1 += 24 ; snez ; addw a0 ; bne a1,s9 (11-15 A_tr_V4A.v:50) *)
  Lemma A_tr_VSNloop : forall (post : list (Z * Z * Z)) (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 S7 S8 V acc hA : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x28 x29 x30 x31 : word),
    AddrA.img_hi <= V -> V + VSIZE <= 2^64 -> (1 <= length post <= 16)%nat -> 0 <= acc ->
    acc + Z.of_nat (length post) <= 16 -> Forall h_wf post ->
    hA + 24 * Z.of_nat (length post) = V + 576 ->
    rw_cells psegs m hA (hcells post) -> mem_inv psegs m ->
    rng RNG V VSIZE -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    (forall (y11 y12 : word),
       ExecF.evtF psegs RNG Q (MS (vsregsA GP SPE S1 S1 S7 S8 V x1 x5 x6 x7 (wz (acc + liveA_count 0 post))
                                     y11 y12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x28 x29 x30 x31)
                              F (wz A_TR_VSNC) fc None m (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (vsregsA GP SPE S1 S1 S7 S8 V x1 x5 x6 x7 (wz acc) (wz hA)
                                  x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x28 x29 x30 x31)
                           F (wz A_TR_VSNL0) fc None m (seg_rom psegs)).
  Proof.
    induction post as [|[[hk p] n] post IH]; intros until x31; intros VI VB LEN A0 A16 HWF EhA VH MI RV RI K;
      [cbn in LEN; lia|].
    unfold vsregsA in *. unfold VSIZE in *.
    cbn [length] in LEN, A16, EhA, VH |- *.
    pose proof (Forall_inv HWF) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
    pose proof (Forall_inv_tail HWF) as HWF'.
    assert (EhA' : hA + 24 + 24 * Z.of_nat (length post) = V + 576) by lia.
    change (hcells ((hk, p, n) :: post)) with (hcells ([] ++ (hk, p, n) :: post)) in VH.
    apply (proj1 (hcells_split3 psegs m hA [] (hk, p, n) post)) in VH. destruct VH as (_ & VE & VH').
    cbn [length] in VE, VH'.
    replace (hA + 24 * Z.of_nat 0) with hA in VE by lia. replace (hA + 24 * Z.of_nat 0 + 24) with (hA + 24) in VH' by lia.
    unfold hcell in VE.
    unfold A_TR_VSNL0.
    (* lw a2,0(a1) ; add a1,a1,24 ; snez a2,a2 ; addw a0,a0,a2 ; bne a1,s9 *)
    zstep. rewrite (sx32_small hk) by lia.
    zstep. zstep.
    rewrite (snez_liveA hk) by lia.
    pose proof (liveA_count_range 0 post) as LCR.
    set (inc := if liveA_hit 0 (hk, 0, 0) then 1 else 0) in *.
    assert (IR : 0 <= inc <= 1) by (subst inc; destruct (liveA_hit 0 (hk, 0, 0)); lia).
    zstep. rewrite (swrap32_id (acc + inc)) by lia || idtac.
    zstep.
    destruct post as [|e post'].
    - cbn [length Z.of_nat] in *. assert (hA + 24 = V + 576) by lia.
      brF_f Br. clear Br.
      cbn [liveA_count] in K. change (liveA_hit 0 (hk, p, n)) with (liveA_hit 0 (hk, 0, 0)) in K. fold inc in K.
      replace (acc + (inc + 0)) with (acc + inc) in K by lia. apply K.
    - cbn [length] in LEN, A16, EhA, EhA'. brF_t Br. clear Br.
      cbn [liveA_count] in K. change (liveA_hit 0 (hk, p, n)) with (liveA_hit 0 (hk, 0, 0)) in K. fold inc in K.
      eapply (IH RNG Q GP SPE S1 S7 S8 V (acc + inc) (hA + 24) m F fc x1 x5 x6 x7);
        [lia| lia| cbn [length] in *; lia| lia| cbn [length] in *; lia| exact HWF'
        | cbn [length] in *; lia| exact VH'| exact MI| exact RV| exact RI|].
      intros y11 y12. replace (acc + inc + liveA_count 0 (e :: post')) with (acc + (inc + liveA_count 0 (e :: post'))) by lia.
      apply K.
  Qed.

  (** ** the      head A_V_SNAP (+ 0x970): a0 := 0, s3 := .str.27, s4 := .str.28, a1 := s11, the count, V's counters, the
      state line with the count as one stacked word (a1 = .str.32, sp - 16, ra + 0x9cc) (11-15 A_tr_V4A.v:103) *)
  Lemma A_tr_VSNH : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 S7 S8 V LO : Z) (v : vmc)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x28 x29 x30 x31 : word),
    AddrA.img_hi <= V -> V + VSIZE <= 2^64 -> VAT psegs m V v -> vmc_wf v -> mem_inv psegs m ->
    stk psegs m LO S1 -> LO + 16 <= S1 -> (V + VSIZE <= S1 - 16 \/ S1 <= V) -> S1 + 704 <= 2^47 ->
    rng RNG V VSIZE -> rng RNG (S1 - 16) 16 -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    (forall (m' : word -> option byte) (cs : list cell),
       munch [(S1 - 16, S1)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (S1 - 16) (C8 (wz (liveA_count 0 (mv_h v))) :: cs) -> stk psegs m' LO (S1 - 16) ->
       cells_size cs = 8%nat -> VAT psegs m' V v ->
       ExecF.evtF psegs RNG Q (MS (vsregsA GP SPE (S1 - 16) S1 S7 S8 V (wz A_TR_VSNR) x5 x6 x7 (wz V)
                                     (wz AddrA.d___str__32) (wz (mv_digest v)) (wz (mv_steps v))
                                     (wz (mv_n_ok v)) (wz (mv_n_liberr v)) (wz (mv_n_skip v))
                                     (wz (mv_last_rc v)) x18 (wz AddrA.d___str__27)
                                     (wz AddrA.d___str__28) x21 x28 x29 x30 x31)
                              F (wz AddrA.f_dsl_vnote) fc None m' (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (vsregsA GP SPE S1 S1 S7 S8 V x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
                                  x28 x29 x30 x31) F (wz A_V_SNAP) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros VI VB V0 WF MI ST LOS SEPV S1B RV RS RI K.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF.
    pose proof (wf_last_rc v WF) as RLR. pose proof (wf_digest v WF) as RDG. pose proof (wf_steps v WF) as RST.
    pose proof (wf_n_ok v WF) as RNO. pose proof (wf_n_liberr v WF) as RNL. pose proof (wf_n_skip v WF) as RNS.
    unfold zi31, zu64 in RLR, RDG, RST, RNO, RNL, RNS.
    pose proof V0 as V0c.
    apply (proj1 (VAT_hsplit psegs _ V v HL)) in V0c. destruct V0c as (_ & VH & _).
    pose proof (liveA_count_range 0 (mv_h v)) as LCR. rewrite HL in LCR. unfold NHANDLES in LCR.
    pose proof (munch_refl [(S1 - 16, S1)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    unfold A_V_SNAP. unfold vsregsA in K |- *.
    (* li a0,0 ; auipc ; auipc ; add s3 ; add s4 ; mv a1,s11 *)
    zstep. zstep. zstep. zstep. zstep. zstep.
    eapply (A_tr_VSNloop (mv_h v) RNG _ GP SPE S1 S7 S8 V 0 (V + 192) m F fc x1 x5 x6 x7 _ x13 x14 x15 x16 x17 x18 _ _ x21
              x28 x29 x30 x31);
      [ exact VI | exact VB | rewrite HL; unfold NHANDLES; lia | lia | rewrite HL; unfold NHANDLES; cbn; lia | exact HWF
      | rewrite HL; unfold NHANDLES; cbn; lia | exact VH | exact MI | exact RV | exact RI | ].
    intros y11 y12. unfold vsregsA. replace (0 + liveA_count 0 (mv_h v)) with (liveA_count 0 (mv_h v)) by lia.
    unfold A_TR_VSNC. unfold VSIZE in *.
    clear VH. vat_open V0.
    (* lw a7,116(s10) ; ld a2,160(s10) ; ld a3,80(s10) ; ld a4,88(s10) ; ld a5,96(s10) ; ld a6,104(s10) *)
    zstep. rewrite (sx32_small (mv_last_rc v)) by lia.
    zstep. zstep. zstep. zstep. zstep.
    (* add sp,sp,-16 ; auipc a1 ; add a1,-672 (.str.32) ; sd a0,0(sp) ; mv a0,s10 ; jal dsl_vnote *)
    zstep. carve_frame 16%nat ST.
    zstep. zstep. zstep. zstep. zstep.
    unfold A_TR_VSNR in K.
    eapply K; first [eassumption| reflexivity| (vat_close; exact V0)].
  Qed.

  (** ** + 0x9cc: add sp,sp,16 ; s2 := 0 ; s5 := s11 = &h[0] -> the slot loop head + 0x9d8 (11-15 A_tr_V4A.v:154) *)
  Lemma A_tr_VSNR : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 S7 S8 V : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x28 x29 x30 x31 : word),
    16 <= S1 -> S1 + 704 <= 2^47 ->
    ExecF.evtF psegs RNG Q (MS (vsregsA GP SPE S1 S1 S7 S8 V x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz 0) x19 x20
                                  (wz (V + 192 + 24 * 0)) x28 x29 x30 x31) F (wz A_TR_VSNI) fc None m (seg_rom psegs)) ->
    ExecF.evtF psegs RNG Q (MS (vsregsA GP SPE (S1 - 16) S1 S7 S8 V x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
                                  x28 x29 x30 x31) F (wz A_TR_VSNR) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S1L S1B K. unfold vsregsA in *. unfold A_TR_VSNR.
    zstep. replace (S1 - 16 + 16) with S1 by lia. zstep. zstep. unfold A_TR_VSNI in K.
    replace (V + 192 + 24 * 0) with (V + 192) in K by lia. exact K.
  Qed.

  (** ** + 0x9d8, slot i (s2 = i, s5 = &h[i]): kind := h[i].kind; 0 -> the step; else S := (the basis from 536(s1), 0, 0) and
      dsl_serialize (a0 = kind, a1 = h[i].p, a2 = h[i].n, a3 = &S, ra + 0xa00) (11-15 A_tr_V4A.v:172) *)
  Lemma A_tr_VSNI : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 S7 S8 V i : Z) (v : vmc)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32) (u0 u1 u2 : word)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x28 x29 x30 x31 : word),
    AddrA.img_hi <= V -> V + VSIZE <= 2^64 -> 0 <= i < 16 -> VAT psegs m V v -> vmc_wf v -> mem_inv psegs m ->
    (V + VSIZE <= S1 + 568 \/ S1 + 588 <= V) -> S1 + 704 <= 2^47 ->
    rw_cells psegs m (S1 + 536) [C8 (wz 1469598103934665603)] ->
    rw_cells psegs m (S1 + 568) [C8 u0; C8 u1; C4 u2] ->
    rng RNG V VSIZE -> rng RNG S1 672 -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    (* a dead slot: the step *)
    (forall (p n : Z), nth_error (mv_h v) (Z.to_nat i) = Some (0, p, n) ->
       ExecF.evtF psegs RNG Q (MS (vsregsA GP SPE S1 S1 S7 S8 V x1 x5 x6 x7 (wz 0) x11 x12 x13 x14 x15 x16 x17
                                     (wz i) x19 x20 (wz (V + 192 + 24 * i)) x28 x29 x30 x31)
                              F (wz A_TR_VSNX) fc None m (seg_rom psegs))) ->
    (* a live slot: dsl_serialize *)
    (forall (m' : word -> option byte) (kd p n : Z), nth_error (mv_h v) (Z.to_nat i) = Some (kd, p, n) -> kd <> 0 ->
       munch [(S1 + 568, S1 + 588)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> VAT psegs m' V v ->
       rw_cells psegs m' (S1 + 568) [C8 (wz 1469598103934665603); C8 (wz 0); C4 (wz 0)] ->
       ExecF.evtF psegs RNG Q (MS (vsregsA GP SPE S1 S1 S7 S8 V (wz A_TR_VSNS) x5 x6 x7 (wz kd) (wz p)
                                     (wz n) (wz (S1 + 568)) x14 x15 x16 x17 (wz i) x19 x20
                                     (wz (V + 192 + 24 * i)) x28 x29 x30 x31)
                              F (wz AddrA.f_dsl_serialize) fc None m' (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (vsregsA GP SPE S1 S1 S7 S8 V x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz i) x19 x20
                                  (wz (V + 192 + 24 * i)) x28 x29 x30 x31) F (wz A_TR_VSNI) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros VI VB IR V0 WF MI SVA S1B SB SC RV RS RI KD KS.
    unfold vsregsA in *. unfold VSIZE in *.
    pose proof (munch_refl [(S1 + 568, S1 + 588)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF.
    pose proof V0 as V0k. pose proof V0 as V0c.
    apply (proj1 (VAT_hsplit psegs _ V v HL)) in V0c. destruct V0c as (VLO & VH & VHI).
    destruct (nth_error (mv_h v) (Z.to_nat i)) as [[[kd p] n]|] eqn:NTH.
    2:{ exfalso. apply nth_error_None in NTH. unfold NHANDLES in HL. lia. }
    pose proof (proj1 (Forall_forall _ _) HWF _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
    destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE). rewrite EHS in VH.
    apply (proj1 (hcells_split3 psegs _ (V + 192) pre (kd, p, n) post)) in VH. destruct VH as (VH1 & VE & VH2).
    rewrite LPRE, Z2Nat.id in VE by lia. unfold hcell in VE. clear VH1 VH2 VLO VHI V0.
    remember (V + 192 + 24 * i) as hA eqn:EhA.
    unfold A_TR_VSNI.
    (* lw a0,0(s5) ; beqz a0 *)
    zstep. rewrite (sx32_small kd) by lia.
    zstep.
    destruct (Z.eq_dec kd 0) as [K0|K0].
    - subst kd. brF_t Br. clear Br. unfold A_TR_VSNX in KD. subst hA. eapply KD; first [exact NTH| reflexivity].
    - brF_f Br. clear Br.
      (* ld a1,536(s1) ; sd a1,568(s1) ; sd zero,576(s1) ; sw zero,584(s1) ; ld a1,8(s5) ; ld a2,16(s5) ; add a3,s1,568 ;
         jal dsl_serialize *)
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      unfold A_TR_VSNS in KS.
      subst hA. eapply KS; [first [exact NTH| reflexivity]| exact K0| eassumption| eassumption| eassumption| | eassumption].
      unfold VAT. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Frame.rw_cells_transport; [exact V0k| eassumption| eassumption|].
      cbn [Frame.disjoint_from]. rewrite vcells_size. unfold VSIZE. clear - SVA. lia.
  Qed.

  (** ** + 0xa00, after dsl_serialize (a0 = rc): rc <> 0 -> the ser=- line; rc = 0 -> S.h closed (the prime from 528(s1)) and
      stored, the ser= line (11-15 A_tr_V4A.v:223) *)
  Lemma A_tr_VSNA : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 S7 S8 V i kd h n t rcv : Z) (v : vmc)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
    AddrA.img_hi <= V -> V + VSIZE <= 2^64 -> 0 <= i < 16 -> VAT psegs m V v -> vmc_wf v ->
    (exists p n', nth_error (mv_h v) (Z.to_nat i) = Some (kd, p, n')) ->
    0 <= h < 2^64 -> 0 <= n < 2^64 -> (t = 0 \/ t = 1) -> 0 <= rcv < 2^64 ->
    rw_cells psegs m (S1 + 528) [C8 (wz 1099511628211)] ->
    rw_cells psegs m (S1 + 568) [C8 (wz h); C8 (wz n); C4 (wz t)] ->
    (V + VSIZE <= S1 + 568 \/ S1 + 588 <= V) -> S1 + 704 <= 2^47 -> mem_inv psegs m ->
    rng RNG V VSIZE -> rng RNG S1 672 -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    let hh := obj_closeA h t in
    let sfx := if t =? 0 then AddrA.d___str__28 else AddrA.d___str__27 in
    (* rc <> 0: the ser=- line *)
    (rcv <> 0 ->
       ExecF.evtF psegs RNG Q (MS (vsregsA GP SPE S1 S1 S7 S8 V (wz A_TR_VSNU) x5 x6 x7 (wz V)
                                     (wz AddrA.d___str__33) (wz i) (wz kd) x14 x15 x16 x17
                                     (wz i) (wz AddrA.d___str__27) (wz AddrA.d___str__28)
                                     (wz (V + 192 + 24 * i)) x28 x29 x30 x31)
                              F (wz AddrA.f_dsl_vnote) fc None m (seg_rom psegs))) ->
    (* rc = 0: the ser= line *)
    (forall (m' : word -> option byte), rcv = 0 ->
       munch [(S1 + 568, S1 + 576)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> VAT psegs m' V v ->
       rw_cells psegs m' (S1 + 568) [C8 (wz hh); C8 (wz n); C4 (wz t)] ->
       ExecF.evtF psegs RNG Q (MS (vsregsA GP SPE S1 S1 S7 S8 V (wz A_TR_VSNX) x5 x6 x7 (wz V)
                                     (wz AddrA.d___str__34) (wz i) (wz kd) (wz n)
                                     (wz hh) (wz sfx) x17
                                     (wz i) (wz AddrA.d___str__27) (wz AddrA.d___str__28)
                                     (wz (V + 192 + 24 * i)) x28 x29 x30 x31)
                              F (wz AddrA.f_dsl_vnote) fc None m' (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (vsregsA GP SPE S1 S1 S7 S8 V x1 x5 x6 x7 (wz rcv) x11 x12 x13
                                  x14 x15 x16 x17 (wz i) (wz AddrA.d___str__27) (wz AddrA.d___str__28)
                                  (wz (V + 192 + 24 * i)) x28 x29 x30 x31)
                           F (wz A_TR_VSNS) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros VI VB IR V0 WF (p0 & n0 & NTH) HR NR TT RCR SLP SC SVA S1B MI RV RS RI hh sfx KU KE.
    unfold vsregsA in *. unfold VSIZE in *.
    pose proof (munch_refl [(S1 + 568, S1 + 576)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF.
    pose proof V0 as V0k. pose proof V0 as V0c.
    apply (proj1 (VAT_hsplit psegs _ V v HL)) in V0c. destruct V0c as (VLO & VH & VHI).
    pose proof (proj1 (Forall_forall _ _) HWF _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
    destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE). rewrite EHS in VH.
    apply (proj1 (hcells_split3 psegs _ (V + 192) pre (kd, p0, n0) post)) in VH. destruct VH as (VH1 & VE & VH2).
    rewrite LPRE, Z2Nat.id in VE by lia. unfold hcell in VE. clear VH1 VH2 VLO VHI V0.
    remember (V + 192 + 24 * i) as hA eqn:EhA.
    unfold A_TR_VSNS.
    (* beqz a0 *)
    zstep.
    destruct (Z.eq_dec rcv 0) as [R0|R0].
    2:{ brF_f Br. clear Br.
        (* lw a3,0(s5) ; auipc a0 ; add a1,a0,-624 (.str.33) ; mv a0,s10 ; mv a2,s2 ; jal dsl_vnote (ra + 0xa1c) *)
        zstep. rewrite (sx32_small kd) by lia. zstep. zstep. zstep. zstep. zstep.
        unfold A_TR_VSNU in KU. subst hA. apply KU. exact R0. }
    subst rcv. brF_t Br. clear Br.
    (* lw a0,584(s1) ; ld a1,568(s1) ; snez ; xor ; ld a2,528(s1) ; mul ; sd a5,568(s1) ; mv a6,s4 ; beqz a0 *)
    zstep. rewrite (sx32_small t) by (clear - TT; lia).
    zstep. zstep.
    replace (Z.b2z (0 <? t)) with t by (clear - TT; destruct TT as [-> | ->]; reflexivity).
    zstep. zstep. zstep.
    rewrite <- (wz_modV (Z.lxor h t * 1099511628211)). fold (obj_closeA h t). fold hh.
    zstep. zstep. zstep.
    unfold A_TR_VSNX in KE.
    destruct TT as [-> | ->].
    - (* t = 0: a6 stays .str.28 *)
      brF_t Br. clear Br.
      zstep. rewrite (sx32_small kd) by lia. zstep. zstep. zstep. zstep. zstep. zstep.
      subst hA. eapply KE; [reflexivity| eassumption| eassumption| eassumption| | eassumption].
      unfold VAT. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Frame.rw_cells_transport; [exact V0k| eassumption| eassumption|].
      cbn [Frame.disjoint_from]. rewrite vcells_size. unfold VSIZE. clear - SVA. lia.
    - (* t = 1: a6 := .str.27 *)
      brF_f Br. clear Br.
      zstep. zstep. rewrite (sx32_small kd) by lia. zstep. zstep. zstep. zstep. zstep. zstep.
      subst hA. eapply KE; [reflexivity| eassumption| eassumption| eassumption| | eassumption].
      unfold VAT. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Frame.rw_cells_transport; [exact V0k| eassumption| eassumption|].
      cbn [Frame.disjoint_from]. rewrite vcells_size. unfold VSIZE. clear - SVA. lia.
  Qed.

  (** ** + 0xa1c: j the step (11-15 A_tr_V4A.v:301) *)
  Lemma A_tr_VSNJ : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 S7 S8 V : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x28 x29 x30 x31 : word),
    ExecF.evtF psegs RNG Q (MS (vsregsA GP SPE S1 S1 S7 S8 V x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
                                  x28 x29 x30 x31) F (wz A_TR_VSNX) fc None m (seg_rom psegs)) ->
    ExecF.evtF psegs RNG Q (MS (vsregsA GP SPE S1 S1 S7 S8 V x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
                                  x28 x29 x30 x31) F (wz A_TR_VSNU) fc None m (seg_rom psegs)).
  Proof. intros until x31. intros K. unfold vsregsA in *. unfold A_TR_VSNU. zstep. unfold A_TR_VSNX in K. exact K. Qed.

  (** ** + 0xa64: s5 += 24 ; s2 += 1 ; s5 <> s9 = &h[16] -> the next slot, else `j target_run+0x56cc` (11-15 A_tr_V4A.v:311) *)
  Lemma A_tr_VSNX : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 S7 S8 V i : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x28 x29 x30 x31 : word),
    AddrA.img_hi <= V -> V + VSIZE <= 2^64 -> 0 <= i < 16 ->
    (i + 1 < 16 ->
       ExecF.evtF psegs RNG Q (MS (vsregsA GP SPE S1 S1 S7 S8 V x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17
                                     (wz (i + 1)) x19 x20 (wz (V + 192 + 24 * (i + 1))) x28 x29 x30 x31)
                              F (wz A_TR_VSNI) fc None m (seg_rom psegs))) ->
    (i + 1 = 16 ->
       ExecF.evtF psegs RNG Q (MS (vsregsA GP SPE S1 S1 S7 S8 V x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17
                                     (wz 16) x19 x20 (wz (V + 576)) x28 x29 x30 x31)
                              F (wz A_TR_JOIN) fc None m (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (vsregsA GP SPE S1 S1 S7 S8 V x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz i) x19 x20
                                  (wz (V + 192 + 24 * i)) x28 x29 x30 x31) F (wz A_TR_VSNX) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros VI VB IR KN KJ. unfold vsregsA in *. unfold VSIZE in *. unfold A_TR_VSNX.
    zstep. zstep. rewrite (swrap32_id (i + 1)) by lia || idtac.
    zstep.
    destruct (Z.eq_dec (i + 1) 16) as [E|N].
    - brF_f Br. clear Br. zstep. unfold A_TR_JOIN in KJ.
      replace (V + 192 + 24 * i + 24) with (V + 576) by lia. rewrite E. apply KJ. exact E.
    - brF_t Br. clear Br. unfold A_TR_VSNI in KN.
      replace (V + 192 + 24 * i + 24) with (V + 192 + 24 * (i + 1)) by lia. apply KN. lia.
  Qed.
End TrV4.
