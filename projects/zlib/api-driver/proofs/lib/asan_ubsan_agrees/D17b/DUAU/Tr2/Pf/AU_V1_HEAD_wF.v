(*                          (                 ; api r2          ASAN+UBSAN, lps         ): the MACHINE WALK of row AU_V1_HEAD
   (AVStmts.V_snap_stmtA, the VM     , sub 0, statement                              ), footprint form (LibA/ExecF.evtF over
   DAUImg.psegs, DUA/Sp/FpKitA last), over              's plain-Z AU register file AU_S06_VOP_wH.aur (= ASpInv.lregsA by
   AU_S06_VOP_wH.lregsA_aur; V = s10, s11 = V + 576, s8 = 1). Module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_V1_HEAD_wF.
   The twin of the 11-15 Both walk                             (     , 0 replay lines), lemma by lemma, over the r2 AU code
   (            dis/target_run.rel.dis). Every out-of-line call ends a lemma at the callee with ra fixed.
     target_run+0x75c  ld s3,456(s1) (the frame slot ta_vh = &V.h[0]) ; mv a1,s3
     target_run+0x764  the live count: lw a2,0(a1) ; add a1,a1,24 ; snez a2,a2 ; addw a0,a0,a2 ; bne a1,s11
     target_run+0x778  lw a7,116(s10) (last_rc) ; ld a2,160 (digest) ; ld a3,80 (steps) ; ld a4,88 (ok) ; ld a5,96 (liberr) ;
                       ld a6,104 (skip) ; add sp,sp,-16 ; a1 = .str.32 ; sd a0,0(sp) (the count) ; mv a0,s10 ;
                       jal dsl_vnote (ra +0x7a8)
     target_run+0x7a8  add sp,sp,16 ; li s2,0 (the slot index; s3 = &h[i])
     target_run+0x7b0  lw a0,0(s3) (kind) ; beqz -> +0x848 ; S := (ld 472(s1) the FNV basis, 0, 0) at s1 + 504 ;
                       ld a1,8(s3) ; ld a2,16(s3) ; a3 = s1 + 504 ; jal dsl_serialize (ra +0x7d8)
     target_run+0x7d8  rc <> 0: a3 = kind ; a1 = .str.33 ; a0 = V ; a2 = i ; jal dsl_vnote (ra +0x7f4) ; +0x7f4 j +0x848
                       rc = 0 (+0x7f8): t = lw 520(s1) ; h = ld 504(s1) ; a5 = (h ^ (t <> 0)) * ld 464(s1) (the prime) ;
                       sd a5,504(s1) ; a6 = t ? .str.27 : .str.28 ; a3 = kind ; a4 = ld 512(s1) (n) ; a1 = .str.34 ;
                       a0 = V ; a2 = i ; jal dsl_vnote (ra +0x848)
     target_run+0x848  add s3,s3,24 ; addw s2,s2,1 ; bne s3,s11 -> +0x7b0 ; j +0x3648 (ASpFrags.A_TR_JOIN)
   r2 changes against the 11-15 walk (counted): the slot address in s3 and the index in s2 (11-15: s2 / s6); the end
   bound s11 (11-15: s3); the state line's format by auipc (11-15: the frame cell s1 + 120); the FNV basis / prime from
   the frame slots s1 + 472 / s1 + 464 and S at s1 + 504 (11-15: s1 + 312 / 304 / 352); the count loop's head loads
   s3 from the slot s1 + 456 (11-15: mv a1,s4); the plain-Z register file WH.aur (11-15: A_tr_J.lregs0). The live count,
   snez_liveA, obj_closeA and wz_modV are AVser_lib's (   ). No hypotheses (walk lemmas). Symbol plus offset only. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA ASpInv ASpFrags AVStmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_S06_VOP_wH.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require AVser_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.   (* sx32_small, swrap32_id *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Module WH := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_S06_VOP_wH.
Module SL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AVser_lib.

(** the     's points (target_run + offset) *)
Definition AU_TR_VSNL0 : Z := (addr! (AddrAU.f_target_run + 0x764)).  (** the live count loop's head *)
Definition AU_TR_VSNC : Z := (addr! (AddrAU.f_target_run + 0x778)).   (** after the count loop *)
Definition AU_TR_VSNR : Z := (addr! (AddrAU.f_target_run + 0x7a8)).   (** after the state line *)
Definition AU_TR_VSNI : Z := (addr! (AddrAU.f_target_run + 0x7b0)).   (** the slot loop's head *)
Definition AU_TR_VSNS : Z := (addr! (AddrAU.f_target_run + 0x7d8)).   (** after the     's dsl_serialize *)
Definition AU_TR_VSNU : Z := (addr! (AddrAU.f_target_run + 0x7f4)).   (** after the ser=- line: j the step *)
Definition AU_TR_VSNX : Z := (addr! (AddrAU.f_target_run + 0x848)).   (** the slot loop's step *)
(** the ser= line's suffix argument: .str.28 ("") / .str.27 (" trunc") *)
Definition au_sfx_str (t : Z) : Z := if t =? 0 then AddrAU.d___str__28 else AddrAU.d___str__27.

Section TrAUV1H.
  Context {rc : runConstT}.

  (** the live count over h, +0x764: lw a2,0(a1) ; add a1,a1,24 ; snez a2,a2 ; addw a0,a0,a2 ; bne a1,s11 *)
  Lemma AU_tr_VSNloop : forall (post : list (Z * Z * Z)) (RNG : footprint) (Q : machine_state -> Prop)
      (SP GP SPE S1 S5 S7 V acc hA : Z) (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word),
    AddrAU.img_hi <= V -> V + VSIZE <= 2^64 -> (1 <= length post <= 16)%nat -> 0 <= acc ->
    acc + Z.of_nat (length post) <= 16 -> Forall h_wf post ->
    hA + 24 * Z.of_nat (length post) = V + 576 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m hA (hcells post) -> rng RNG V VSIZE ->
    (forall (y11 y12 : word),
       ExecF.evtF psegs RNG Q (MS (WH.aur SP GP SPE S1 S5 S7 V x1 x5 x6 x7 (Z_to_bv 64 (acc + SL.liveA_count 0 post)) y11 y12
                                     x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31)
                              FR (Z_to_bv 64 AU_TR_VSNC) fc None m (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (WH.aur SP GP SPE S1 S5 S7 V x1 x5 x6 x7 (Z_to_bv 64 acc) (Z_to_bv 64 hA)
                                  x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31)
                           FR (Z_to_bv 64 AU_TR_VSNL0) fc None m (seg_rom psegs)).
  Proof.
    induction post as [|[[hk p] n] post IH]; intros until x31; intros VI VB LEN A0 A16 HWF EhA VH RV K;
      [cbn in LEN; lia|].
    unfold WH.aur in *. unfold VSIZE in *.
    cbn [length] in LEN, A16, EhA, VH |- *.
    pose proof (Forall_inv HWF) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
    pose proof (Forall_inv_tail HWF) as HWF'.
    assert (EhA' : hA + 24 + 24 * Z.of_nat (length post) = V + 576) by lia.
    change (hcells ((hk, p, n) :: post)) with (hcells ([] ++ (hk, p, n) :: post)) in VH.
    apply (proj1 (hcells_split3 psegs m hA [] (hk, p, n) post)) in VH. destruct VH as (_ & VE & VH').
    cbn [length] in VE, VH'.
    replace (hA + 24 * Z.of_nat 0) with hA in VE by lia. replace (hA + 24 * Z.of_nat 0 + 24) with (hA + 24) in VH' by lia.
    unfold hcell in VE.
    unfold AU_TR_VSNL0.
    (* lw hk ; add a1,24 ; snez ; addw a0 ; bne a1,s11 *)
    zstep. rewrite (sx32_small hk) by lia.
    zstep. zstep.
    rewrite (SL.snez_liveA hk) by lia.
    pose proof (SL.liveA_count_range 0 post) as LCR.
    set (inc := if SL.liveA_hit 0 (hk, 0, 0) then 1 else 0) in *.
    assert (IR : 0 <= inc <= 1) by (subst inc; destruct (SL.liveA_hit 0 (hk, 0, 0)); lia).
    zstep. rewrite (swrap32_id (acc + inc)) by lia || idtac.
    zstep.
    destruct post as [|e post'].
    - cbn [length Z.of_nat] in *. assert (hA + 24 = V + 576) by lia.
      first [brF_f Br; try clear Br | if_false].
      cbn [SL.liveA_count] in K. change (SL.liveA_hit 0 (hk, p, n)) with (SL.liveA_hit 0 (hk, 0, 0)) in K. fold inc in K.
      replace (acc + (inc + 0)) with (acc + inc) in K by lia. apply K.
    - cbn [length] in LEN, A16, EhA, EhA'. first [brF_t Br; try clear Br | if_true].
      cbn [SL.liveA_count] in K. change (SL.liveA_hit 0 (hk, p, n)) with (SL.liveA_hit 0 (hk, 0, 0)) in K. fold inc in K.
      eapply (IH RNG Q SP GP SPE S1 S5 S7 V (acc + inc) (hA + 24) m FR fc x1 x5 x6 x7);
        [lia| lia| cbn [length] in *; lia| lia| cbn [length] in *; lia| exact HWF'
        | cbn [length] in *; lia| exact VH'| exact RV|].
      intros y11 y12. replace (acc + inc + SL.liveA_count 0 (e :: post')) with (acc + (inc + SL.liveA_count 0 (e :: post'))) by lia.
      apply K.
  Qed.

  (** the      head, AVStmts.A_V_SNAP = +0x75c (a0 = 0): ld s3,456(s1) ; mv a1,s3 ; the count loop ; lw a7 last_rc ;
      ld a2 digest ; ld a3 steps ; ld a4 ok ; ld a5 liberr ; ld a6 skip ; add sp,sp,-16 ; a1 = .str.32 ;
      sd a0,0(sp) (the count) ; mv a0,s10 ; jal dsl_vnote (ra +0x7a8) *)
  Lemma AU_tr_VSNH : forall (RNG : footprint) (Q : machine_state -> Prop) (SP GP SPE S1 S5 S7 V LO : Z) (v : vmc)
      (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word),
    AddrAU.img_hi <= V -> V + VSIZE <= 2^64 -> VAT psegs m V v -> vmc_wf v ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m ->
    stk psegs m LO SP -> LO + 16 <= SP -> (V + VSIZE <= LO \/ SP <= V) ->
    SP <= S1 -> S1 + 536 <= 2^64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (S1 + 456) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (V + 192))] ->
    rng RNG V VSIZE -> rng RNG (SP - 16) 16 -> rng RNG (S1 + 456) 8 ->
    (forall (m' : word -> option byte) (cs : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cell),
       munch [(SP - 16, SP)] m m' -> wmono psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' (SP - 16)
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (SL.liveA_count 0 (mv_h v))) :: cs) ->
       stk psegs m' LO (SP - 16) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs = 8%nat ->
       ExecF.evtF psegs RNG Q (MS (WH.aur (SP - 16) GP SPE S1 S5 S7 V (Z_to_bv 64 AU_TR_VSNR) x5 x6 x7 (Z_to_bv 64 V)
                                     (Z_to_bv 64 AddrAU.d___str__32) (Z_to_bv 64 (mv_digest v)) (Z_to_bv 64 (mv_steps v))
                                     (Z_to_bv 64 (mv_n_ok v)) (Z_to_bv 64 (mv_n_liberr v)) (Z_to_bv 64 (mv_n_skip v))
                                     (Z_to_bv 64 (mv_last_rc v)) x18 (Z_to_bv 64 (V + 192)) x20 x22 x25 x28 x29 x30 x31)
                              FR (Z_to_bv 64 AddrAU.f_dsl_vnote) fc None m' (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (WH.aur SP GP SPE S1 S5 S7 V x1 x5 x6 x7 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17 x18 x19
                                  x20 x22 x25 x28 x29 x30 x31) FR (Z_to_bv 64 AVStmts.A_V_SNAP) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros VI VB V0 WF MI ST LOS SEPV SPS S1B SL456 RV RS RS456 K.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF.
    pose proof (wf_last_rc v WF) as RLR. pose proof (wf_digest v WF) as RDG. pose proof (wf_steps v WF) as RST.
    pose proof (wf_n_ok v WF) as RNO. pose proof (wf_n_liberr v WF) as RNL. pose proof (wf_n_skip v WF) as RNS.
    unfold zi31, zu64 in RLR, RDG, RST, RNO, RNL, RNS.
    pose proof V0 as V0c.
    apply (proj1 (VAT_hsplit psegs _ V v HL)) in V0c. destruct V0c as (_ & VH & _).
    pose proof (SL.liveA_count_range 0 (mv_h v)) as LCR. rewrite HL in LCR. unfold NHANDLES in LCR.
    pose proof (munch_refl [(SP - 16, SP)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V0. unfold VSIZE in *.
    unfold AVStmts.A_V_SNAP. unfold WH.aur in K |- *.
    (* ld s3,456(s1) ; mv a1,s3 *)
    zstep. zstep.
    eapply (AU_tr_VSNloop (mv_h v) RNG _ SP GP SPE S1 S5 S7 V 0 (V + 192) m FR fc x1 x5 x6 x7 x12 x13 x14 x15 x16 x17 x18
              (Z_to_bv 64 (V + 192)) x20 x22 x25 x28 x29 x30 x31);
      [ exact VI | unfold VSIZE; exact VB | rewrite HL; unfold NHANDLES; lia | lia | rewrite HL; unfold NHANDLES; cbn; lia
      | exact HWF | rewrite HL; unfold NHANDLES; cbn; lia | exact VH | unfold VSIZE; exact RV | ].
    intros y11 y12. unfold WH.aur. replace (0 + SL.liveA_count 0 (mv_h v)) with (SL.liveA_count 0 (mv_h v)) by lia.
    unfold AU_TR_VSNC.
    (* lw a7 last_rc ; ld a2 digest ; ld a3 steps ; ld a4 ok ; ld a5 liberr ; ld a6 skip *)
    zstep. rewrite (sx32_small (mv_last_rc v)) by lia.
    zstep. zstep. zstep. zstep. zstep.
    (* add sp,-16 ; auipc ; add a1 (.str.32) ; sd a0,0(sp) ; mv a0,s10 ; jal dsl_vnote *)
    zstep. carve_frame 16%nat ST.
    zstep. zstep. zstep. zstep. zstep.
    unfold AU_TR_VSNR in K.
    eapply K; first [eassumption| reflexivity].
  Qed.

  (** +0x7a8: add sp,sp,16 ; li s2,0 (s3 = &h[0] kept) *)
  Lemma AU_tr_VSNR : forall (RNG : footprint) (Q : machine_state -> Prop) (SP GP SPE S1 S5 S7 V : Z)
      (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x22 x25 x28 x29 x30 x31 : word),
    ExecF.evtF psegs RNG Q (MS (WH.aur SP GP SPE S1 S5 S7 V x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17
                                  (Z_to_bv 64 0) (Z_to_bv 64 (V + 192 + 24 * 0)) x20 x22 x25 x28 x29 x30 x31)
                           FR (Z_to_bv 64 AU_TR_VSNI) fc None m (seg_rom psegs)) ->
    ExecF.evtF psegs RNG Q (MS (WH.aur (SP - 16) GP SPE S1 S5 S7 V x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18
                                  (Z_to_bv 64 (V + 192)) x20 x22 x25 x28 x29 x30 x31)
                           FR (Z_to_bv 64 AU_TR_VSNR) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold WH.aur in *. unfold AU_TR_VSNR.
    zstep. replace (SP - 16 + 16) with SP by lia. zstep. unfold AU_TR_VSNI in K.
    replace (V + 192 + 24 * 0) with (V + 192) in K by lia. exact K.
  Qed.

  (** +0x7b0, slot i (s2 = i, s3 = &h[i]): lw a0,0(s3) ; beqz a0 -> the step ; else S := (the FNV basis from
      s1 + 472, 0, 0) at s1 + 504 ; ld a1,8(s3) ; ld a2,16(s3) ; a3 := &S ; jal dsl_serialize (ra +0x7d8) *)
  Lemma AU_tr_VSNI : forall (RNG : footprint) (Q : machine_state -> Prop) (SP GP SPE S1 S5 S7 V i fb : Z) (v : vmc)
      (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32) (u0 u1 u2 : word)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x25 x28 x29 x30 x31 : word),
    AddrAU.img_hi <= V -> V + VSIZE <= 2^64 -> 0 <= i < 16 -> 0 <= fb < 2^64 ->
    VAT psegs m V v -> vmc_wf v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m ->
    V + VSIZE <= S1 -> S1 + 536 <= 2^64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (S1 + 472) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 fb)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (S1 + 504)
      [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 u0; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 u1; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 u2] ->
    rng RNG V VSIZE -> rng RNG (S1 + 472) 8 -> rng RNG (S1 + 504) 20 ->
    (* a dead slot: the step *)
    (forall (p n : Z), nth_error (mv_h v) (Z.to_nat i) = Some (0, p, n) ->
       ExecF.evtF psegs RNG Q (MS (WH.aur SP GP SPE S1 S5 S7 V x1 x5 x6 x7 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
                                     (Z_to_bv 64 i) (Z_to_bv 64 (V + 192 + 24 * i)) x20 x22 x25 x28 x29 x30 x31)
                              FR (Z_to_bv 64 AU_TR_VSNX) fc None m (seg_rom psegs))) ->
    (* a live slot: dsl_serialize *)
    (forall (m' : word -> option byte) (kd p n : Z), nth_error (mv_h v) (Z.to_nat i) = Some (kd, p, n) -> kd <> 0 ->
       munch [(S1 + 504, S1 + 524)] m m' -> wmono psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m' ->
       VAT psegs m' V v ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' (S1 + 504)
         [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 fb); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 0);
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 0)] ->
       ExecF.evtF psegs RNG Q (MS (WH.aur SP GP SPE S1 S5 S7 V (Z_to_bv 64 AU_TR_VSNS) x5 x6 x7 (Z_to_bv 64 kd) (Z_to_bv 64 p)
                                     (Z_to_bv 64 n) (Z_to_bv 64 (S1 + 504)) x14 x15 x16 x17
                                     (Z_to_bv 64 i) (Z_to_bv 64 (V + 192 + 24 * i)) x20 x22 x25 x28 x29 x30 x31)
                              FR (Z_to_bv 64 AddrAU.f_dsl_serialize) fc None m' (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (WH.aur SP GP SPE S1 S5 S7 V x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17
                                  (Z_to_bv 64 i) (Z_to_bv 64 (V + 192 + 24 * i)) x20 x22 x25 x28 x29 x30 x31)
                           FR (Z_to_bv 64 AU_TR_VSNI) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros VI VB IR FBR V0 WF MI VS1 S1B SL472 SC RV RS472 RS KD KS.
    unfold WH.aur in *. unfold VSIZE in *.
    pose proof (munch_refl [(S1 + 504, S1 + 524)] m) as MU. pose proof (wmono_refl psegs m) as WM.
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
    unfold AU_TR_VSNI.
    (* lw kd ; beqz kd *)
    zstep. rewrite (sx32_small kd) by lia.
    zstep.
    destruct (Z.eq_dec kd 0) as [K0|K0].
    - subst kd. first [brF_t Br; try clear Br | if_true]. unfold AU_TR_VSNX in KD. subst hA.
      eapply KD; first [exact NTH| reflexivity].
    - first [brF_f Br; try clear Br | if_false].
      (* ld a1,472(s1) ; sd a1,504(s1) ; sd zero,512(s1) ; sw zero,520(s1) ; ld p ; ld n ; a3 = &S ; jal dsl_serialize *)
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      unfold AU_TR_VSNS in KS.
      subst hA. eapply KS; [first [exact NTH| reflexivity]| exact K0| eassumption| eassumption| eassumption| | eassumption].
      unfold VAT. eapply rw_cells_transport; [exact V0k| eassumption| eassumption|].
      rewrite vcells_size. unfold VSIZE. cbn. lia.
  Qed.

  (** +0x7d8, after dsl_serialize (a0 = rc): rc <> 0 -> the ser=- line (a1 = .str.33, a2 = i, a3 = kind, ra +0x7f4) ;
      rc = 0 -> S.h closed with the prime from s1 + 464 and stored, the ser= line (a1 = .str.34, a2 = i, a3 = kind,
      a4 = S.n, a5 = S.h, a6 = .str.28 / .str.27, ra = the step +0x848) *)
  Lemma AU_tr_VSNA : forall (RNG : footprint) (Q : machine_state -> Prop) (SP GP SPE S1 S5 S7 V i kd h n t rcv : Z) (v : vmc)
      (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x22 x25 x28 x29 x30 x31 : word),
    AddrAU.img_hi <= V -> V + VSIZE <= 2^64 -> 0 <= i < 16 -> VAT psegs m V v -> vmc_wf v ->
    (exists p n', nth_error (mv_h v) (Z.to_nat i) = Some (kd, p, n')) ->
    0 <= h < 2^64 -> 0 <= n < 2^64 -> (t = 0 \/ t = 1) -> 0 <= rcv < 2^64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (S1 + 464) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 1099511628211)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (S1 + 504)
      [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 h); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 n);
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 t)] ->
    V + VSIZE <= S1 -> S1 + 536 <= 2^64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m ->
    rng RNG V VSIZE -> rng RNG (S1 + 464) 8 -> rng RNG (S1 + 504) 20 ->
    let hh := SL.obj_closeA h t in
    (* rc <> 0: the ser=- line *)
    (rcv <> 0 ->
       ExecF.evtF psegs RNG Q (MS (WH.aur SP GP SPE S1 S5 S7 V (Z_to_bv 64 AU_TR_VSNU) x5 x6 x7 (Z_to_bv 64 V)
                                     (Z_to_bv 64 AddrAU.d___str__33) (Z_to_bv 64 i) (Z_to_bv 64 kd) x14 x15 x16 x17
                                     (Z_to_bv 64 i) (Z_to_bv 64 (V + 192 + 24 * i)) x20 x22 x25 x28 x29 x30 x31)
                              FR (Z_to_bv 64 AddrAU.f_dsl_vnote) fc None m (seg_rom psegs))) ->
    (* rc = 0: the ser= line *)
    (forall (m' : word -> option byte), rcv = 0 ->
       munch [(S1 + 504, S1 + 512)] m m' -> wmono psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m' ->
       VAT psegs m' V v ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' (S1 + 504)
         [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 hh); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 n);
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 t)] ->
       ExecF.evtF psegs RNG Q (MS (WH.aur SP GP SPE S1 S5 S7 V (Z_to_bv 64 AU_TR_VSNX) x5 x6 x7 (Z_to_bv 64 V)
                                     (Z_to_bv 64 AddrAU.d___str__34) (Z_to_bv 64 i) (Z_to_bv 64 kd) (Z_to_bv 64 n)
                                     (Z_to_bv 64 hh) (Z_to_bv 64 (au_sfx_str t)) x17
                                     (Z_to_bv 64 i) (Z_to_bv 64 (V + 192 + 24 * i)) x20 x22 x25 x28 x29 x30 x31)
                              FR (Z_to_bv 64 AddrAU.f_dsl_vnote) fc None m' (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (WH.aur SP GP SPE S1 S5 S7 V x1 x5 x6 x7 (Z_to_bv 64 rcv) x11 x12 x13
                                  x14 x15 x16 x17 (Z_to_bv 64 i) (Z_to_bv 64 (V + 192 + 24 * i)) x20 x22 x25 x28 x29 x30 x31)
                           FR (Z_to_bv 64 AU_TR_VSNS) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros VI VB IR V0 WF (p0 & n0 & NTH) HR NR TT RCR SLP SC VS1 S1B MI RV RS464 RS hh KU KE.
    unfold WH.aur in *. unfold VSIZE in *.
    pose proof (munch_refl [(S1 + 504, S1 + 512)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF.
    pose proof V0 as V0k. pose proof V0 as V0c.
    apply (proj1 (VAT_hsplit psegs _ V v HL)) in V0c. destruct V0c as (VLO & VH & VHI).
    pose proof (proj1 (Forall_forall _ _) HWF _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
    destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE). rewrite EHS in VH.
    apply (proj1 (hcells_split3 psegs _ (V + 192) pre (kd, p0, n0) post)) in VH. destruct VH as (VH1 & VE & VH2).
    rewrite LPRE, Z2Nat.id in VE by lia. unfold hcell in VE. clear VH1 VH2 VLO VHI V0.
    remember (V + 192 + 24 * i) as hA eqn:EhA.
    unfold AU_TR_VSNS.
    (* beqz rc *)
    zstep.
    destruct (Z.eq_dec rcv 0) as [R0|R0].
    2:{ first [brF_f Br; try clear Br | if_false].
        (* lw a3 kind ; auipc ; add a1 (.str.33) ; mv a0,s10 ; mv a2,s2 ; jal dsl_vnote (ra +0x7f4) *)
        zstep. rewrite (sx32_small kd) by lia. zstep. zstep. zstep. zstep. zstep.
        unfold AU_TR_VSNU in KU. subst hA. apply KU. exact R0. }
    subst rcv. first [brF_t Br; try clear Br | if_true].
    (* lw t ; ld h ; snez ; xor ; ld prime ; mul ; sd S.h ; beqz t *)
    zstep. rewrite (sx32_small t) by (clear - TT; lia).
    zstep. zstep.
    replace (Z.b2z (0 <? t)) with t by (clear - TT; destruct TT as [-> | ->]; reflexivity).
    zstep. zstep. zstep.
    rewrite <- (SL.wz_modV (Z.lxor h t * 1099511628211)). fold (SL.obj_closeA h t). fold hh.
    zstep. zstep.
    unfold AU_TR_VSNX in KE. unfold au_sfx_str in KE.
    destruct TT as [-> | ->].
    - (* t = 0: auipc ; add a6 (.str.28) *)
      first [brF_t Br; try clear Br | if_true].
      zstep. zstep.
      zstep. rewrite (sx32_small kd) by lia. zstep. zstep. zstep. zstep. zstep. zstep.
      subst hA. eapply KE; [reflexivity| eassumption| eassumption| eassumption| | eassumption].
      unfold VAT. eapply rw_cells_transport; [exact V0k| eassumption| eassumption|].
      rewrite vcells_size. unfold VSIZE. cbn. lia.
    - (* t = 1: auipc ; add a6 (.str.27) ; j *)
      first [brF_f Br; try clear Br | if_false].
      zstep. zstep. zstep.
      zstep. rewrite (sx32_small kd) by lia. zstep. zstep. zstep. zstep. zstep. zstep.
      subst hA. eapply KE; [reflexivity| eassumption| eassumption| eassumption| | eassumption].
      unfold VAT. eapply rw_cells_transport; [exact V0k| eassumption| eassumption|].
      rewrite vcells_size. unfold VSIZE. cbn. lia.
  Qed.

  (** +0x7f4: j the step *)
  Lemma AU_tr_VSNJ : forall (RNG : footprint) (Q : machine_state -> Prop) (R : bvmap 5 word) (FR : bvmap 5 word) (fc : bv 32)
      (m : word -> option byte),
    ExecF.evtF psegs RNG Q (MS R FR (Z_to_bv 64 AU_TR_VSNX) fc None m (seg_rom psegs)) ->
    ExecF.evtF psegs RNG Q (MS R FR (Z_to_bv 64 AU_TR_VSNU) fc None m (seg_rom psegs)).
  Proof. intros RNG Q R FR fc m K. unfold AU_TR_VSNU. zstep. unfold AU_TR_VSNX in K. exact K. Qed.

  (** +0x848: add s3,s3,24 ; addw s2,s2,1 ; bne s3,s11 -> the next slot, else j the join *)
  Lemma AU_tr_VSNX : forall (RNG : footprint) (Q : machine_state -> Prop) (SP GP SPE S1 S5 S7 V i : Z)
      (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x25 x28 x29 x30 x31 : word),
    AddrAU.img_hi <= V -> V + VSIZE <= 2^64 -> 0 <= i < 16 ->
    (i + 1 < 16 ->
       ExecF.evtF psegs RNG Q (MS (WH.aur SP GP SPE S1 S5 S7 V x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17
                                     (Z_to_bv 64 (i + 1)) (Z_to_bv 64 (V + 192 + 24 * (i + 1))) x20 x22 x25 x28 x29 x30 x31)
                              FR (Z_to_bv 64 AU_TR_VSNI) fc None m (seg_rom psegs))) ->
    (i + 1 = 16 ->
       ExecF.evtF psegs RNG Q (MS (WH.aur SP GP SPE S1 S5 S7 V x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17
                                     (Z_to_bv 64 16) (Z_to_bv 64 (V + 576)) x20 x22 x25 x28 x29 x30 x31)
                              FR (Z_to_bv 64 ASpFrags.A_TR_JOIN) fc None m (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (WH.aur SP GP SPE S1 S5 S7 V x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17
                                  (Z_to_bv 64 i) (Z_to_bv 64 (V + 192 + 24 * i)) x20 x22 x25 x28 x29 x30 x31)
                           FR (Z_to_bv 64 AU_TR_VSNX) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros VI VB IR KN KJ. unfold WH.aur in *. unfold VSIZE in *. unfold AU_TR_VSNX.
    zstep. zstep. rewrite (swrap32_id (i + 1)) by lia || idtac.
    zstep.
    destruct (Z.eq_dec (i + 1) 16) as [E|N].
    - first [brF_f Br; try clear Br | if_false]. zstep. unfold ASpFrags.A_TR_JOIN in KJ.
      replace (V + 192 + 24 * i + 24) with (V + 576) by lia. rewrite E. apply KJ. exact E.
    - first [brF_t Br; try clear Br | if_true]. unfold AU_TR_VSNI in KN.
      replace (V + 192 + 24 * i + 24) with (V + 192 + 24 * (i + 1)) by lia. apply KN. lia.
  Qed.
End TrAUV1H.
