(*                        (                   ,              ): THE MACHINE SEGMENTS of dsl.c's dsl_cstr on r2          UBSAN
   (pin                     , lps         ), the callee of arm 8's name and comment (target_run+0x178c, +0x17b0).
                                           (       ; plain-tactic source w2), the same four segments, on the r2 UBSan code
   (objdump, function-relative;                               ): a 48-byte frame, ra at 40, s0 at 32, s1 at 24, s2 at 16, the
   length cell at 8 ZEROED before dsl_take ([sd zero,8(sp)] at dsl_cstr+0x18). Register roles: s0 = V, s1 = len, s2 = p.
     csU_enter  dsl_cstr+0x0:  prologue ; s0 = V ; len := 0 ; dsl_take(V, 128, &len)            (ra dsl_cstr+0x28)
     csU_mid    dsl_cstr+0x28: s1 = len ; len >> 16 != 0 -> NULL | s2 = p ; dsl_zalloc(V, len + 1) (ra dsl_cstr+0x44)
     csU_null   dsl_cstr+0x44, a0 = 0: s0 := 0 (dsl_cstr+0x64) ; a0 = s0 ; epilogue ; ret
     csU_copy   dsl_cstr+0x44, a0 = q <> 0: s0 = q ; len = 0 -> a0 = q, epilogue, ret | memcpy(q, p, len) as a CALL
                (ra dsl_cstr+0x60 ; r2 UBSan: not the 11-15 tail call), then [j +0x68] ; a0 = s0 = q ; epilogue ; ret.
   The memcpy contract is the built D17b/DU/F_memcpy.memcpy_spec (   ). Addresses only through AddrU (addr!). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr MState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg F_memcpy.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition U_CSTR : Z := AddrU.f_dsl_cstr.
Definition U_CS_RET_TAKE : Z := (addr! (AddrU.f_dsl_cstr + 0x28)).     (** ra of cstr's [jal dsl_take] *)
Definition U_CS_RET_ZALLOC : Z := (addr! (AddrU.f_dsl_cstr + 0x44)).   (** ra of cstr's [jal dsl_zalloc] *)
Definition U_CS_RET_MC : Z := (addr! (AddrU.f_dsl_cstr + 0x60)).       (** ra of cstr's [jal memcpy] *)

Section CStrU.
  Variables (x1 x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
            (F : bvmap 5 word) (fc : bv 32) (sp vA lo : Z).
  Hypothesis HvA : zu64 vA.
  Hypothesis LO : lo + 48 <= sp.
  Hypothesis SPH : sp <= 2^64.

  (** dsl_cstr's frame as cells at sp - 48 (bytes 0 .. 8 are never written) *)
  Definition cs_frameU (m : word -> option byte) (j : list byte) (len : word) : Prop :=
    rw_cells psegs m (sp + -48) [CB 8 j; C8 len; C8 x18; C8 x9; C8 x8; C8 x1].

  (** [csU_enter]: prologue ; s0 = V ; len := 0 ; dsl_take(V, 128, &len) *)
  Lemma csU_enter : forall (Q : machine_state -> Prop) (m : word -> option byte)
      (x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
    stk psegs m lo sp -> mem_inv psegs m ->
    (forall (m' : word -> option byte) (j : list byte),
       munch [(sp - 48, sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo (sp + -48) ->
       cs_frameU m' j (Z_to_bv 64 0) ->
       evt psegs Q
         (MS (mkR (Z_to_bv 64 U_CS_RET_TAKE) (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9
                  (Z_to_bv 64 vA) (Z_to_bv 64 128) (Z_to_bv 64 (sp + -40)) x13 x14 x15 x16 x17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 AddrU.f_dsl_take) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U_CSTR) fc None m (seg_rom psegs)).
  Proof using HvA LO SPH.
    intros Q m x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 ST MI K. unfold zu64 in HvA.
    unfold U_CSTR, U_CS_RET_TAKE, cs_frameU in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (munch_refl [(sp - 48, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    zstep. carve_frame 48%nat ST.
    eapply (rw_cells_split_CB psegs _ _ [] 48 junk [] [8;8;8;8;8;8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
    (* sd ra / s0 / s1 / s2 ; mv s0,a0 ; sd zero,8(sp) ; li a1,128 ; addi a2,sp,8 ; jal dsl_take *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    eapply K; eassumption.
  Qed.

  (** [csU_mid]: back from dsl_take (a0 = p): s1 = len ; len >> 16 = 0 (len < 2^16) ; s2 = p ; a1 = len + 1 ; a0 = V ;
      jal dsl_zalloc *)
  Lemma csU_mid : forall (Q : machine_state -> Prop) (m : word -> option byte) (j : list byte) (len : Z) (pw : word)
      (y1 y9 y11 y12 y13 y14 y15 x16 x17 x28 x29 x30 x31 : word),
    0 <= len < 65536 -> cs_frameU m j (Z_to_bv 64 len) ->
    evt psegs Q
      (MS (mkR (Z_to_bv 64 U_CS_RET_ZALLOC) (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) (Z_to_bv 64 len)
               (Z_to_bv 64 vA) (Z_to_bv 64 (len + 1)) y12 y13 y14 y15 x16 x17
               pw x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrU.f_dsl_zalloc) fc None m (seg_rom psegs)) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) y9 pw y11 y12 y13 y14 y15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (ret_pc (Z_to_bv 64 U_CS_RET_TAKE)) fc None m (seg_rom psegs)).
  Proof using HvA LO SPH.
    intros Q m j len pw y1 y9 y11 y12 y13 y14 y15 x16 x17 x28 x29 x30 x31 LR FR K. unfold zu64 in HvA.
    unfold U_CS_RET_TAKE, U_CS_RET_ZALLOC, cs_frameU in *.
    replace (ret_pc (Z_to_bv 64 (addr! (AddrU.f_dsl_cstr + 0x28)))) with (Z_to_bv 64 (addr! (AddrU.f_dsl_cstr + 0x28))) by (apply bv_eq; vm_compute; reflexivity).
    (* ld s1,8(sp) ; srli a1,s1,16 ; bnez a1 *)
    zstep. zstep. zstep.
    br_f_by B0 ltac:(rewrite Z.shiftr_div_pow2 in B0 by lia; rewrite Z.div_small in B0 by lia; lia). try clear B0.
    (* mv s2,a0 ; addi a1,s1,1 ; mv a0,s0 ; jal dsl_zalloc *)
    zstep. zstep. zstep. zstep. exact K.
  Qed.

  (** [csU_null]: back from dsl_zalloc, a0 = 0: s0 := 0 ; a0 = s0 ; epilogue ; ret 0 *)
  Lemma csU_null : forall (Q : machine_state -> Prop) (m : word -> option byte) (j : list byte) (len : Z) (pw : word)
      (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    stk psegs m lo (sp + -48) -> cs_frameU m j (Z_to_bv 64 len) -> mem_inv psegs m ->
    (forall (m' : word -> option byte), m' = m -> stk psegs m' lo sp ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 y5 y6 y7 x8 x9 (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
              F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) x3 x4 y5 y6 y7 (Z_to_bv 64 vA) (Z_to_bv 64 len) (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17
               pw x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (ret_pc (Z_to_bv 64 U_CS_RET_ZALLOC)) fc None m (seg_rom psegs)).
  Proof using HvA LO SPH.
    intros Q m j len pw y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 ST FR MI K. unfold zu64 in HvA.
    unfold U_CS_RET_ZALLOC, cs_frameU in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    replace (ret_pc (Z_to_bv 64 (addr! (AddrU.f_dsl_cstr + 0x44)))) with (Z_to_bv 64 (addr! (AddrU.f_dsl_cstr + 0x44))) by (apply bv_eq; vm_compute; reflexivity).
    (* beqz a0 -> +0x64 ; li s0,0 ; mv a0,s0 ; ld ra / s0 / s1 / s2 ; addi sp,48 ; ret *)
    zstep. br_t B0. try clear B0.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep.
    apply evt_done. eapply K; [reflexivity| exact ST].
  Qed.

  (** [csU_copy]: back from dsl_zalloc, a0 = q <> 0: s0 = q ; len == 0 -> a0 = q, epilogue, ret | a0 = q ; a1 = p ; a2 = len ;
      jal memcpy ; j +0x68 ; a0 = s0 = q ; epilogue ; ret *)
  Lemma csU_copy : forall (Q : machine_state -> Prop) (m : word -> option byte) (j : list byte) (len p q : Z) (src junk : list byte)
      (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    stk psegs m lo (sp + -48) -> cs_frameU m j (Z_to_bv 64 len) -> mem_inv psegs m ->
    0 < q -> q + len < 2^64 -> 0 <= len < 65536 -> length src = Z.to_nat len -> rw_cells psegs m q [CB (Z.to_nat len) junk] ->
    (* the source, when there is one to copy *)
    (0 < len -> zu64 p /\ p + len <= 2^64 /\ bytes_at psegs m p src /\ (p + len <= q \/ q + len <= p)) ->
    (* the destination is apart from the free stack and from cstr's frame *)
    (q + len <= lo \/ sp <= q) ->
    (forall (m' : word -> option byte) (z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word),
       munch [(q, q + len)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo sp ->
       rw_cells psegs m' q [CB (Z.to_nat len) src] ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 z5 z6 z7 x8 x9 (Z_to_bv 64 q) z11 z12 z13 z14 z15 z16 z17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 z28 z29 z30 z31)
              F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) x3 x4 y5 y6 y7 (Z_to_bv 64 vA) (Z_to_bv 64 len) (Z_to_bv 64 q) y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 p) x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (ret_pc (Z_to_bv 64 U_CS_RET_ZALLOC)) fc None m (seg_rom psegs)).
  Proof using HvA LO SPH.
    intros Q m j len p q src junk y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 ST FR MI Hq QB LR LEN DST SRCF APART K.
    unfold zu64 in HvA. unfold U_CS_RET_ZALLOC, U_CS_RET_MC, cs_frameU in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    replace (ret_pc (Z_to_bv 64 (addr! (AddrU.f_dsl_cstr + 0x44)))) with (Z_to_bv 64 (addr! (AddrU.f_dsl_cstr + 0x44))) by (apply bv_eq; vm_compute; reflexivity).
    (* beqz a0 ; mv s0,a0 ; beqz s1 *)
    zstep. try (br_f B0; try clear B0).
    zstep. zstep. destruct (Z.eq_dec len 0) as [L0|L1].
    - (* len = 0: no copy ; mv a0,s0 ; ld ra / s0 / s1 / s2 ; addi sp,48 ; ret *)
      subst len. try (br_t B1; try clear B1).
      assert (Es : src = []) by (destruct src; [reflexivity| cbn in LEN; lia]). subst src.
      zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep.
      apply evt_done. eapply K; [apply munch_refl| apply wmono_refl| exact MI| exact ST|].
      destruct junk; [exact DST| cbn in DST; destruct DST as [[[W _] _] _]; cbn in W; lia].
    - destruct (SRCF ltac:(lia)) as (HP & PB & SRC & SEP). unfold zu64 in HP.
      pose proof (bytes_at_bound _ _ _ _ SRC) as SB.
      try (br_f B1; try clear B1).
      (* mv a0,s0 ; mv a1,s2 ; mv a2,s1 ; jal memcpy *)
      zstep. zstep. zstep. zstep.
      eapply evt_cut.
      { eapply (memcpy_spec (Z_to_bv 64 (addr! (AddrU.f_dsl_cstr + 0x60))) (Z_to_bv 64 (sp + -48)) x3 x4 _ _ _
                  (Z_to_bv 64 q) (Z_to_bv 64 len) (Z_to_bv 64 q) (Z_to_bv 64 p) (Z_to_bv 64 len) _ _ _ _ _
                  (Z_to_bv 64 p) x19 x20 x21 x22 x23 x24 x25 x26 x27 _ _ _ _ F fc _ src junk);
          rewrite ?unsigned_lit by lia; [exact SRC| exact LEN| exact DST| exact SEP| exact MI]. }
      cbv beta. intros ms' PO. unfold memcpy_post in PO.
      destruct PO as (t0 & t1 & t2 & a1' & a2' & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & -> & MU & WM & MI' & DST' & SRC').
      rewrite ?unsigned_lit in MU by lia. rewrite ?unsigned_lit in DST' by lia.
      assert (FR' : rw_cells psegs m' (sp + -48) [CB 8 j; C8 (Z_to_bv 64 len); C8 x18; C8 x9; C8 x8; C8 x1]).
      { eapply rw_cells_transport; [exact FR| exact MU| exact WM|]. cbn [disjoint_from cells_size csize Nat.add]. split; [lia| exact I]. }
      assert (ST' : stk psegs m' lo (sp + -48)).
      { eapply stk_transport_disjoint; [exact ST| exact MU| exact WM| cbn; lia]. }
      rewrite (ret_pc_even (addr! (AddrU.f_dsl_cstr + 0x60))) by (cbn; lia).
      (* j +0x68 ; mv a0,s0 ; ld ra / s0 / s1 / s2 ; addi sp,48 ; ret *)
      clear FR ST. rename FR' into FR. rename ST' into ST.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep.
      apply evt_done. eapply K; [exact MU| exact WM| exact MI'| exact ST| exact DST'].
  Qed.
End CStrU.
