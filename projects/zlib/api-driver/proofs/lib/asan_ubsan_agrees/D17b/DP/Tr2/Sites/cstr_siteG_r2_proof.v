(*                          for        (                          ,              's assignment       ): PROOF of the site
                                 (author          , md5         ), generic in the representation as stated (librep / hp free,
   LR_FRAME / LR_VM the statement's own first premises). Module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.cstr_siteG_r2_proof.
   Section Hypothesis (exactly the 11-15 one the statement header leaves to the proof): MALLOC : rmalloc_stmt
   (11-15 w2 D17b/DP/Sp/A_cstrGO.v:199;        discharges it from RF_malloc_spec.rmalloc_spec).
   Part 1 = the r2 walk of dsl_cstr, the 11-15 w2 D17b/DP/Sp/A8P_cseg.v (csP_enter / csP_mid / csP_null / csP_copy) word for
   word in a module of the same name: r2 dsl_cstr is the 11-15 code at the same offsets (dsl_cstr+0x0 .. +0x84;          's
   header), its addresses through w2's r2 AddrP; the only text change is its frame import (Tr2/PSpFrame for zjunk / junk8_C8).
   Part 2 = the 11-15 A_cstrGO.v cstr_siteG (l.205-557), the same steps, over the r2 library of                     
   (P_dsl_take_spec), Tr2/Sp/PA_a26 (take_sim ...), Tr2/Sp/PA_zsite (zalloc_siteP librep hp LR_FRAME MALLOC, its premise list
   the 11-15 one), Tr2/Sp/PA_minv / PA_fr_lib / PA_lib / PA_model / P_stage / P_u16_u64 / PA_mut, F_memcpy (memcpy_spec), the
   sites dsl_zalloc_spec_r2 / zinl_mallocO_r2 / zinl_grantO_r2 (P_ZALLOC_STACK, zgrant, zgrow_c, vwin_al).
   r2 changes in the text: V at SPF + 520 (11-15: 536); the footprint bound SPF + 1224 (11-15: 1240); the 7-name pactx_ok
   (           C1). The helper lemmas munch_catO / cb_zero_snocO / cb_snocO and the tactics fr_side / readdrG / readdrH / st4
   are the 11-15 file's own (l.76-124), copied with its text. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg F_memcpy RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP RDriver_ctx.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_aflag P_u16_u64 PA_fr_lib PA_lib PA_minv PA_model PA_mut PA_zsite P_take P_stage PA_a26.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec ArmKitP DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import dsl_zalloc_spec_r2 zinl_mallocO_r2 zinl_grantO_r2 cstr_siteG_r2.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(* ==================================================================== *)
(** * Part 1. The walk of dsl_cstr (11-15 A8P_cseg.v, word for word; r2 dsl_cstr = the 11-15 code at the same offsets) *)
(* ==================================================================== *)
Module A8P_cseg.
Definition P_CSTR : Z := AddrP.f_dsl_cstr.
Definition P_CS_RET_TAKE : Z := (addr! (AddrP.f_dsl_cstr + 0x24)).     (** ra of cstr's [jal dsl_take] *)
Definition P_CS_RET_ZALLOC : Z := (addr! (AddrP.f_dsl_cstr + 0x48)).   (** ra of cstr's [jal dsl_zalloc] *)

(** the length cell's junk bytes as a word *)
Lemma cs_len_recastP : forall m A (a b : list byte) rest, rw_cells psegs m A (CB 8 a :: CB 8 b :: rest) ->
  rw_cells psegs m A (CB 8 a :: C8 (Z_to_bv 64 (zjunk b)) :: rest).
Proof.
  intros m A a b rest [[Hwf Hb] Hw]. cbn [cells_wf cell_wf] in Hwf. destruct Hwf as (La & Lb & Hr).
  split; [split|].
  - cbn [cells_wf cell_wf]. tauto.
  - pose proof (junk8_C8 b Lb) as J. cbn [cells_bytes cbytes] in J, Hb |- *. rewrite app_nil_r in J. rewrite J. exact Hb.
  - cbn [cells_size csize] in Hw |- *. exact Hw.
Qed.

Section CStrP.
  Variables (x1 x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
            (F : bvmap 5 word) (fc : bv 32) (sp vA lo : Z).
  Hypothesis HvA : zu64 vA.
  Hypothesis LO : lo + 48 <= sp.
  Hypothesis SPH : sp <= 2^64.

  (** dsl_cstr's frame as cells at sp - 48 (bytes 0 .. 8 are never written) *)
  Definition cs_frameP (m : word -> option byte) (j : list byte) (len : word) : Prop :=
    rw_cells psegs m (sp + -48) [CB 8 j; C8 len; C8 x18; C8 x9; C8 x8; C8 x1].

  (** [csP_enter]: prologue ; s1 = V ; dsl_take(V, 128, &len) *)
  Lemma csP_enter : forall (Q : machine_state -> Prop) (m : word -> option byte)
      (x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
    stk psegs m lo sp -> mem_inv psegs m ->
    (forall (m' : word -> option byte) (j : list byte) (lw : word),
       munch [(sp - 48, sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo (sp + -48) ->
       cs_frameP m' j lw ->
       evt psegs Q
         (MS (mkR (Z_to_bv 64 P_CS_RET_TAKE) (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 vA)
                  (Z_to_bv 64 vA) (Z_to_bv 64 128) (Z_to_bv 64 (sp + -40)) x13 x14 x15 x16 x17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 AddrP.f_dsl_take) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_CSTR) fc None m (seg_rom psegs)).
  Proof.
    intros Q m x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 ST MI K. unfold zu64 in HvA.
    unfold P_CSTR, P_CS_RET_TAKE, cs_frameP in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (munch_refl [(sp - 48, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    zstep. carve_frame 48%nat ST.
    eapply (rw_cells_split_CB psegs _ _ [] 48 junk [] [8;8;8;8;8;8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
    (* sd ra / s0 / s1 / s2 ; mv s1,a0 ; li a1,128 ; addi a2,sp,8 ; jal dsl_take *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    name_mem m1.
    lazymatch goal with H : rw_cells psegs m1 (sp + -48) (CB 8 ?a :: CB 8 ?b :: ?rest) |- _ =>
      pose proof (cs_len_recastP m1 (sp + -48) a b rest H) as FRc end.
    eapply K; eassumption.
  Qed.

  (** [csP_mid]: back from dsl_take (a0 = p): s0 = len ; len >> 16 = 0 (len <= 128) ; s2 = p ; a1 = len + 1 ; a0 = V ;
      jal dsl_zalloc *)
  Lemma csP_mid : forall (Q : machine_state -> Prop) (m : word -> option byte) (j : list byte) (len : Z) (pw : word)
      (y1 y8 y11 y12 y13 y14 y15 x16 x17 x28 x29 x30 x31 : word),
    0 <= len < 65536 -> cs_frameP m j (Z_to_bv 64 len) ->
    evt psegs Q
      (MS (mkR (Z_to_bv 64 P_CS_RET_ZALLOC) (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 (Z_to_bv 64 len) (Z_to_bv 64 vA)
               (Z_to_bv 64 vA) (Z_to_bv 64 (len + 1)) y12 y13 y14 y15 x16 x17
               pw x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrP.f_dsl_zalloc) fc None m (seg_rom psegs)) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 y8 (Z_to_bv 64 vA) pw y11 y12 y13 y14 y15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (ret_pc (Z_to_bv 64 P_CS_RET_TAKE)) fc None m (seg_rom psegs)).
  Proof.
    intros Q m j len pw y1 y8 y11 y12 y13 y14 y15 x16 x17 x28 x29 x30 x31 LR FR K. unfold zu64 in HvA.
    unfold P_CS_RET_TAKE, P_CS_RET_ZALLOC, cs_frameP in *.
    replace (ret_pc (Z_to_bv 64 (addr! (AddrP.f_dsl_cstr + 0x24)))) with (Z_to_bv 64 (addr! (AddrP.f_dsl_cstr + 0x24))) by (apply bv_eq; vm_compute; reflexivity).
    (* ld s0,8(sp) ; srli a1,s0,16 ; beqz a1 *)
    zstep. zstep. zstep.
    br_t_by B0 ltac:(rewrite Z.shiftr_div_pow2 in B0 by lia; rewrite Z.div_small in B0 by lia; lia). try clear B0.
    (* mv s2,a0 ; addi a1,s0,1 ; mv a0,s1 ; jal dsl_zalloc *)
    zstep. zstep. zstep. zstep. exact K.
  Qed.

  (** [csP_null]: back from dsl_zalloc, a0 = 0: epilogue ; ret 0 *)
  Lemma csP_null : forall (Q : machine_state -> Prop) (m : word -> option byte) (j : list byte) (len : Z) (pw : word)
      (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    stk psegs m lo (sp + -48) -> cs_frameP m j (Z_to_bv 64 len) -> mem_inv psegs m ->
    (forall (m' : word -> option byte), m' = m -> stk psegs m' lo sp ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 y5 y6 y7 x8 x9 (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
              F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) x3 x4 y5 y6 y7 (Z_to_bv 64 len) (Z_to_bv 64 vA) (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17
               pw x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (ret_pc (Z_to_bv 64 P_CS_RET_ZALLOC)) fc None m (seg_rom psegs)).
  Proof.
    intros Q m j len pw y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 ST FR MI K. unfold zu64 in HvA.
    unfold P_CS_RET_ZALLOC, cs_frameP in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    replace (ret_pc (Z_to_bv 64 (addr! (AddrP.f_dsl_cstr + 0x48)))) with (Z_to_bv 64 (addr! (AddrP.f_dsl_cstr + 0x48))) by (apply bv_eq; vm_compute; reflexivity).
    (* beqz a0 ; ld ra / s0 / s1 / s2 ; addi sp,48 ; ret *)
    zstep. br_t B0. try clear B0.
    zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep.
    apply evt_done. eapply K; [reflexivity| exact ST].
  Qed.

  (** [csP_copy]: back from dsl_zalloc, a0 = q <> 0: len == 0 -> epilogue, ret q | a1 = p ; a2 = len ; epilogue ;
      j memcpy (a tail call: memcpy returns q to dsl_cstr's caller) *)
  Lemma csP_copy : forall (Q : machine_state -> Prop) (m : word -> option byte) (j : list byte) (len p q : Z) (src junk : list byte)
      (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    stk psegs m lo (sp + -48) -> cs_frameP m j (Z_to_bv 64 len) -> mem_inv psegs m ->
    0 < q -> q + len < 2^64 -> 0 <= len < 65536 -> length src = Z.to_nat len -> rw_cells psegs m q [CB (Z.to_nat len) junk] ->
    (0 < len -> zu64 p /\ p + len <= 2^64 /\ bytes_at psegs m p src /\ (p + len <= q \/ q + len <= p)) ->
    (q + len <= lo \/ sp <= q) ->
    (forall (m' : word -> option byte) (z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word),
       munch [(q, q + len)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo sp ->
       rw_cells psegs m' q [CB (Z.to_nat len) src] ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 z5 z6 z7 x8 x9 (Z_to_bv 64 q) z11 z12 z13 z14 z15 z16 z17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 z28 z29 z30 z31)
              F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) x3 x4 y5 y6 y7 (Z_to_bv 64 len) (Z_to_bv 64 vA) (Z_to_bv 64 q) y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 p) x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (ret_pc (Z_to_bv 64 P_CS_RET_ZALLOC)) fc None m (seg_rom psegs)).
  Proof.
    intros Q m j len p q src junk y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 ST FR MI Hq QB LR LEN DST SRCF APART K.
    unfold zu64 in HvA. unfold P_CS_RET_ZALLOC, cs_frameP in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    replace (ret_pc (Z_to_bv 64 (addr! (AddrP.f_dsl_cstr + 0x48)))) with (Z_to_bv 64 (addr! (AddrP.f_dsl_cstr + 0x48))) by (apply bv_eq; vm_compute; reflexivity).
    (* beqz a0 ; beqz s0 *)
    zstep. try (br_f B0; try clear B0).
    zstep. destruct (Z.eq_dec len 0) as [L0|L1].
    - subst len. try (br_t B1; try clear B1).
      assert (Es : src = []) by (destruct src; [reflexivity| cbn in LEN; lia]). subst src.
      zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep.
      apply evt_done. eapply K; [apply munch_refl| apply wmono_refl| exact MI| exact ST|].
      destruct junk; [exact DST| cbn in DST; destruct DST as [[[W _] _] _]; cbn in W; lia].
    - destruct (SRCF ltac:(lia)) as (HP & PB & SRC & SEP). unfold zu64 in HP.
      pose proof (bytes_at_bound _ _ _ _ SRC) as SB.
      try (br_f B1; try clear B1).
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep.
      eapply evt_cut.
      { eapply (memcpy_spec x1 (Z_to_bv 64 sp) x3 x4 _ _ _ x8 x9
                  (Z_to_bv 64 q) (Z_to_bv 64 p) (Z_to_bv 64 len) _ _ _ _ _
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 _ _ _ _ F fc m src junk);
          rewrite ?unsigned_lit by lia; [exact SRC| exact LEN| exact DST| exact SEP| exact MI]. }
      cbv beta. intros ms' PO. unfold memcpy_post in PO.
      destruct PO as (t0 & t1 & t2 & a1' & a2' & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & -> & MU & WM & MI' & DST' & SRC').
      rewrite ?unsigned_lit in MU by lia. rewrite ?unsigned_lit in DST' by lia.
      apply evt_done. eapply K; [exact MU| exact WM| exact MI'| | exact DST'].
      eapply stk_transport_disjoint; [exact ST| exact MU| exact WM| cbn; lia].
  Qed.
End CStrP.
End A8P_cseg.

(* ==================================================================== *)
(** * Part 2. The site proof (11-15 A_cstrGO.v l.76-124 helpers, l.205-557 cstr_siteG) *)
(* ==================================================================== *)
Lemma munch_catO : forall (W1 W2 : list (Z * Z)) (m1 m2 m3 : mem), munch W1 m1 m2 -> munch W2 m2 m3 -> munch (W1 ++ W2) m1 m3.
Proof.
  intros W1 W2 m1 m2 m3 H1 H2 x O.
  assert (OO : outside W1 (bv_unsigned x) /\ outside W2 (bv_unsigned x)).
  { clear H1 H2. induction W1 as [|[l h] W1 IH]; cbn [app outside] in O |- *; [split; [exact I| exact O]|].
    destruct O as [Oa Ob]. destruct (IH Ob) as [X Y]. split; [split; [exact Oa| exact X]| exact Y]. }
  destruct OO as [O1 O2]. rewrite (H2 x O2). exact (H1 x O1).
Qed.
Lemma cb_zero_snocO : forall (m : mem) A (n : nat), rw_cells psegs m A [CB (n + 1) (repeat (Z_to_bv 8 0) (n + 1))] ->
  rw_cells psegs m A [CB n (repeat (Z_to_bv 8 0) n)] /\ rw_cells psegs m (A + Z.of_nat n) [CB 1 [Z_to_bv 8 0]].
Proof.
  intros m A n H.
  assert (H' : rw_cells psegs m A ([CB n (repeat (Z_to_bv 8 0) n)] ++ [CB 1 [Z_to_bv 8 0]])).
  { eapply (InitMem.rw_cells_recast psegs); [exact H| | |].
    - cbn. split; [apply repeat_length| split; [reflexivity| exact I]].
    - cbn [app cells_bytes cbytes]. rewrite !app_nil_r. rewrite repeat_app. reflexivity.
    - cbn [app cells_size csize]. lia. }
  apply (proj1 (rw_cells_app psegs m A _ _)) in H'. cbn [cells_size csize] in H'. rewrite Nat.add_0_r in H'. exact H'.
Qed.
Lemma cb_snocO : forall (m : mem) A (n : nat) (bs : list byte) (b : byte), length bs = n ->
  rw_cells psegs m A [CB n bs] -> rw_cells psegs m (A + Z.of_nat n) [CB 1 [b]] ->
  rw_cells psegs m A [CB (length (bs ++ [b])) (bs ++ [b])].
Proof.
  intros m A n bs b L H1 H2.
  assert (H' : rw_cells psegs m A ([CB n bs] ++ [CB 1 [b]])).
  { apply (proj2 (rw_cells_app psegs m A _ _)). split; [exact H1|]. cbn [cells_size csize]. rewrite Nat.add_0_r. exact H2. }
  eapply (InitMem.rw_cells_recast psegs); [exact H'| | |].
  - cbn [cells_wf cell_wf]. split; [reflexivity| exact I].
  - cbn [app cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
  - cbn [app cells_size csize]. rewrite length_app. cbn [length]. lia.
Qed.

Local Ltac fr_side WA HP SI CE MU WM := try first [exact WA| exact HP| exact SI| exact CE| exact MU| exact WM].
Local Ltac readdrG a' :=
  lazymatch goal with
  | |- rw_cells _ _ ?a _ => replace a with a' by first [ cbn [cells_size csize Nat.add]; clear; lia | cbn; clear; lia ]
  end.
Local Ltac readdrH H a' :=
  lazymatch type of H with
  | rw_cells _ _ ?a _ => replace a with a' in H by first [ cbn [cells_size csize Nat.add]; clear; lia | cbn; clear; lia ]
  end.
Local Ltac st4 := unfold RERRNO, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP, PAEF_BLOCK, PAEF_EXT, PDSL_STATICS, PGOT_STDOUT, PSTDOUT_CONST; cbn; lia.

Section CstrSiteProof.
  Context {rc : runConstT}.
  Hypothesis MALLOC : rmalloc_stmt.   (* 11-15 A_cstrGO.v:199 *)

  Lemma implM_prefixC : forall {A} (c0 : Monad.M PState A) s Q ms,
    evt psegs (fun ms' => implM psegs c0 s Q ms') ms -> implM psegs c0 s Q ms.
  Proof using Type. intros A c0 s Q ms H0. eapply implM_evt; [exact H0|]. intros ms' H'; exact H'. Qed.

  Lemma cstr_siteG_r2_proof : forall (librep : mem -> DS -> list Z -> list block -> list block -> Prop) (hp : option DslZlib.zobj -> Z -> Prop),
    cstr_siteG_r2_stmt librep hp.
  Proof.
    intros librep hp LR_FRAME LR_VM.
    intros F d st m c LA LBL errv sp FR fc x1 x3 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           AOK V REL WF CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI AUX ST LOC SPS SP16 DI FRM.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF, P_CSTR_STACK, P_ZALLOC_STACK, RMALLOC_STACK in *.
    pose proof (u8_pre_ofA hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    pose proof PRE as (_ & _ & _ & _ & PL & PCFEc & FEPL & _ & _).
    pose proof (wf_pc c WFC) as Rpc. unfold zu64 in Rpc.
    assert (ZPL : zlength (d_prog d) = mv_prog_len c) by (rewrite <- PL, to_bytes_length; reflexivity).
    assert (PLEN : mv_prog c + mv_prog_len c <= ATOP) by (rewrite E1, <- ZPL; exact PTOP).
    assert (PCFE : d_pc d <= d_fe d) by (pose proof PCFEc as X; rewrite E3, E5 in X; exact X).
    assert (CAPR : Z.of_N CSTR_CAP <= 65535) by (unfold CSTR_CAP; lia).
    unfold wz in *.
    set (P := to_bytes (d_prog d)) in *.
    set (capz := Z.of_N CSTR_CAP) in *.
    assert (CAP0 : 0 <= capz) by (subst capz; unfold CSTR_CAP; lia).
    assert (CAPV : capz = 128) by reflexivity.
    (* ---- the model: dsl_cstr = dsl_take ;; dsl_dup _ 1 ; the take as one state function ---- *)
    unfold DslPrimD.dsl_cstr.
    eapply (implMD_run_bind (DslPrimD.dsl_take DslZlib.Lz CSTR_CAP) (takeD CSTR_CAP)); [intros st0; apply dsl_take_run|].
    pose proof (take_sim hp (ac_pay F) (ac_cfg F) CSTR_CAP d c REL WF CAPR) as (SB & SR & SW & SK).
    fold capz in SB, SR. fold P in SB, SR. unfold take_src in SB, SR. cbn [fst snd] in SB, SR.
    pose proof (takeD_prstep CSTR_CAP d) as PS.
    pose proof (takeD_bytes CSTR_CAP d (vw_prog _ WF)) as FBI.
    set (lit := fst (takeD CSTR_CAP d)) in *. set (dt := snd (takeD CSTR_CAP d)) in *.
    assert (MF : mf 0 d dt) by (apply prstep_mf; [exact PS| exact PCFE]).
    assert (DI' : dinv dt) by (eapply prstep_dinv; [exact PS| exact PCFE| exact DI]).
    pose proof (take_w_range c P capz CAP0 PCFEc) as (TW0 & TW1 & TW2).
    pose proof (u16_bounds (mv_frame_end c) P (mv_pc c) PCFEc) as [U16R PC1R].
    change (snd (u16_fun (mv_frame_end c) P (mv_pc c))) with (u16_pc c P) in PC1R.
    assert (LENn : zlength lit = take_w c P capz).
    { pose proof (f_equal (@length _) SB) as SL. rewrite to_bytes_length, length_firstn, length_skipn in SL.
      unfold zlength. cbv delta [DslBytes.byte] in SL |- *. clear - SL TW0 TW1 FEPL PL PC1R Rpc. lia. }
    pose proof SK as (KP & KC & KFE & KH & KT & KA & KB & KS & KN & KOB & KOW & KDG & KTE).
    assert (LR0 : 0 <= Z.of_nat (length lit) <= 128)
      by (unfold zlength in LENn; cbv delta [DslBytes.byte] in LENn |- *; clear - LENn TW0 TW2 CAPV; lia).
    cbv beta.
    (* ---- the machine: cstr's prologue ---- *)
    apply implM_prefixC.
    eapply (A8P_cseg.csP_enter x1 x3 (Z_to_bv 64 RATP) x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc sp (ac_sp F + 520) (ac_lo F)
              ltac:(clear - LOC; lia)); [exact ST| exact MEMI|].
    intros m1 j lw MU1 WM1 MI1 ST1 CF1. unfold A8P_cseg.cs_frameP in CF1.
    change [CB 8 j; C8 lw; C8 x18; C8 x9; C8 x8; C8 x1] with ([CB 8 j] ++ ([C8 lw] ++ [C8 x18; C8 x9; C8 x8; C8 x1])) in CF1.
    apply (proj1 (rw_cells_app psegs m1 _ _ _)) in CF1. destruct CF1 as [CFa CF1].
    apply (proj1 (rw_cells_app psegs m1 _ _ _)) in CF1. destruct CF1 as [CFb CFc].
    readdrH CFb (sp + -40). readdrH CFc (sp + -32).
    assert (V1 : VAT psegs m1 (ac_sp F + 520) c).
    { unfold VAT in V |- *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1|].
      rewrite VmCells.vcells_size. unfold VSIZE. cbn [disjoint_from]. clear - SPS. split; [right; lia| exact I]. }
    assert (PAY1 : bytes_at psegs m1 (ac_pay F) P).
    { eapply bytes_at_transport; [exact PAY| exact MU1|]. cbn [disjoint_from]. rewrite PL.
      clear - PLEN E1 CE LOC. split; [left; lia| exact I]. }
    (* ---- dsl_take(V, 128, &len) from cstr's frame ---- *)
    eapply evt_cut.
    { eapply (P_dsl_take_spec (sp + -48) (ac_sp F + 520) (sp + -40) c P capz (ac_lo F) lw m1 FR fc);
        [ exact V1 | rewrite E1; unfold u8ro; exact PAY1 | exact MI1 | exact PRE | clear - CAP0 CAPR; lia
        | exact CFb | clear - SP16; Z.div_mod_to_equations; lia | left; clear - SPS; lia | right; clear; lia
        | right; clear - PLEN CE LOC; lia
        | exact ST1 | clear - LOC; lia | clear - SP16; Z.div_mod_to_equations; lia | clear - SPS; lia | clear - PLEN CE; lia ]. }
    cbv beta. intros ms' PO. unfold P_dsl_take_post in PO.
    destruct PO as (y1 & y11 & y12 & y13 & y14 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2 & ST2 & OC2).
    assert (SLICE2 : 0 < take_w c P capz ->
              ac_pay F <= take_ptrP c P /\ take_ptrP c P + take_w c P capz <= ac_pay F + zlength (d_prog d)
              /\ bytes_at psegs m2 (take_ptrP c P) (to_bytes lit)).
    { intros POS.
      assert (TWE0 : mv_frame_end c <= u16_pc c P -> take_w c P capz = 0)
        by (intros GE; unfold take_w; rewrite (proj2 (Z.ltb_ge _ _) GE); reflexivity).
      destruct (Z_lt_ge_dec (u16_pc c P) (mv_frame_end c)) as [LT|GE];
        [| rewrite (TWE0 ltac:(clear - GE; lia)) in POS; clear - POS; lia].
      assert (TPE : take_ptrP c P = mv_prog c + u16_pc c P)
        by (unfold take_ptrP; rewrite (proj2 (Z.ltb_lt _ _) LT); reflexivity).
      rewrite TPE, E1.
      split; [clear - PC1R Rpc; lia|]. split; [rewrite ZPL; clear - TW1 FEPL; lia|].
      rewrite SB.
      unfold u8ro in PB2.
      pose proof (bytes_at_skipnP m2 (mv_prog c) P (Z.to_nat (u16_pc c P)) PB2) as SK1.
      replace (Z.of_nat (Nat.min (Z.to_nat (u16_pc c P)) (length P))) with (u16_pc c P) in SK1
        by (clear - PC1R Rpc FEPL PL; lia).
      rewrite E1 in SK1. apply bytes_at_firstnP. exact SK1. }
    set (len := take_w c P capz) in *.
    assert (CFa2 : rw_cells psegs m2 (sp + -48) [CB 8 j]).
    { eapply rw_cells_transport; [exact CFa| exact MU2| exact WM2|]. cbn [disjoint_from cells_size csize Nat.add].
      clear - SPS. repeat split; try exact I; lia. }
    assert (CFc2 : rw_cells psegs m2 (sp + -32) [C8 x18; C8 x9; C8 x8; C8 x1]).
    { eapply rw_cells_transport; [exact CFc| exact MU2| exact WM2|]. cbn [disjoint_from cells_size csize Nat.add].
      clear - SPS. repeat split; try exact I; lia. }
    assert (CF2 : A8P_cseg.cs_frameP x1 x8 x9 x18 sp m2 j (Z_to_bv 64 len)).
    { unfold A8P_cseg.cs_frameP.
      change [CB 8 j; C8 (Z_to_bv 64 len); C8 x18; C8 x9; C8 x8; C8 x1]
        with ([CB 8 j] ++ ([C8 (Z_to_bv 64 len)] ++ [C8 x18; C8 x9; C8 x8; C8 x1])).
      apply (proj2 (rw_cells_app psegs m2 _ _ _)). split; [exact CFa2|].
      apply (proj2 (rw_cells_app psegs m2 _ _ _)). split.
      - readdrG (sp + -40). exact OC2.
      - readdrG (sp + -32). exact CFc2. }
    pose proof (munch_catO _ _ _ _ _ MU1 MU2) as MU12. cbn [app] in MU12.
    pose proof (wmono_trans psegs _ _ _ WM1 WM2) as WM12.
    assert (WA : warm [(sp - 48, sp); (ac_sp F + 520 + 16, ac_sp F + 520 + 24); (sp + -40, sp + -40 + 8); (sp + -48 - 32, sp + -48)]
                   (ac_lo F) (ac_sp F + 1224) []).
    { apply warm_cons_stk; [clear - LOC; lia| clear - SPS; lia|]. apply warm_cons_stk; [clear - ALO; lia| clear; lia|].
      apply warm_cons_stk; [clear - LOC; lia| clear - SPS; lia|]. apply warm_cons_stk; [clear - LOC; lia| clear - SPS; lia|]. apply warm_nil. }
    assert (SI : scr_ivs LA []) by (intros iv []).
    pose proof (lb_not_tail st (ac_lb F) LA LBL m (ac_buf F) HP INB) as BNT.
    assert (INBL : In (ac_buf F) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact INB).
    assert (CH2 : arena_chain psegs m2 (mv_arena (take_vmc c P capz)) (d_arena dt) LA).
    { rewrite KA. change (mv_arena (take_vmc c P capz)) with (mv_arena c).
      eapply arena_chain_frame_arm; fr_side WA HP SI CE MU12 WM12; [intros b Hb; exact Hb| exact CH]. }
    assert (SCR2 : scratch_ok m2 dt LA).
    { eapply (scratch_ok_frame st (ac_lb F ++ LA ++ LBL)); [exact SCR| exact KT| exact HP| | exact MU12| exact WM12|].
      - intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb.
      - constructor; [left; cbn; clear - CE LOC; lia|]. constructor; [left; cbn; clear - CE ALO; lia|].
        constructor; [left; cbn; clear - CE LOC; lia|]. constructor; [left; cbn; clear - CE LOC; lia| constructor]. }
    assert (HP2 : RHEAP st (ac_lb F ++ LA ++ LBL) m2) by (eapply RHEAP_frame_arm; fr_side WA HP SI CE MU12 WM12).
    assert (LR2 : librep m2 dt (pws (take_vmc c P capz)) LA LBL).
    { change (pws (take_vmc c P capz)) with (pws c).
      apply (LR_VM m2 d dt (pws c) LA LBL); [| exact KH| exact KT| exact KB| exact KA].
      eapply librep_frame_arm; fr_side WA HP SI CE MU12 WM12; first [exact LR_FRAME| exact LR| (eapply arena_chain_blocks_of; exact CH)]. }
    assert (AEF2 : aef_cells psegs PAEF_BLOCK PAEF_EXT m2 dt).
    { assert (AEF' : aef_cells psegs PAEF_BLOCK PAEF_EXT m2 d) by (eapply aef_cells_frame_arm; fr_side WA HP SI CE MU12 WM12; exact AEF).
      unfold aef_cells in AEF' |- *. rewrite KC, KS, KN. exact AEF'. }
    assert (SO2 : stdout_file m2 (ps_so st)).
    { eapply RDriver_ctx.stdout_file_munch; [exact MU12| exact WM12| | exact SO]. intros a Ha. unfold RDriver_ctx.stdout_addr in Ha. cbn [outside].
      clear - Ha CE AL AH ALO LOC SPS. repeat split; try exact I; lia. }
    assert (PAY2 : bytes_at psegs m2 (ac_pay F) (to_bytes (d_prog dt))).
    { rewrite KP. eapply bytes_at_blk_frame_arm; fr_side WA HP SI CE MU12 WM12;
        first [exact INBL| exact BNT| exact PAY| (unfold zlength in *; rewrite ?to_bytes_length; clear - IB1 IB2 IB3; lia)]. }
    assert (CFG2 : bytes_at psegs m2 (ac_cfg F) (to_bytes (d_cfg dt))).
    { rewrite KC. eapply bytes_at_blk_frame_arm; fr_side WA HP SI CE MU12 WM12;
        first [exact INBL| exact BNT| exact CFG| (unfold zlength in *; rewrite ?to_bytes_length; clear - IB1 IB2 IB3; lia)]. }
    assert (ERR2 : rw_cells psegs m2 RERRNO [C4 errv]) by (eapply errno_frame_arm; fr_side WA HP SI CE MU12 WM12; exact ERR).
    assert (UP2 : stdout_ptr_cells m2) by (eapply stdout_ptr_cells_frame_arm; fr_side WA HP SI CE MU12 WM12; exact UP).
    assert (UR2 : prelro_cells0 m2) by (eapply prelro_cells0_frame_arm; fr_side WA HP SI CE MU12 WM12; exact UR).
    assert (AUX2 : rauxv_ok m2 (ac_ab F)) by (eapply rauxv_ok_frame_arm; fr_side WA HP SI CE MU12 WM12; [clear - AAB; lia| exact AUX]).
    assert (PR12 : presP F (winVP F) m m2).
    { intros a Ha HC. split; [| intros X; apply WM12; exact X]. apply MU12. rewrite wa_unsigned by (clear - Ha; lia).
      unfold pclient, winVP, plib_w, GLOBALS_TOP, PRELRO_LO, P_V_OFF in HC. cbv beta in HC. cbn [outside].
      destruct HC as [[H1 H2]|[(b & Hb & Hr)|[HC NU]]].
      - clear - H1 H2 SPS. repeat split; try exact I; lia.
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (B1 & _ & _ & B4 & _).
        clear - Hr B1 B4 CE ALO LOC SPS. repeat split; try exact I; lia.
      - clear - HC AL CE ALO LOC SPS. repeat split; try exact I; lia. }
    assert (RP12 : rpres (ac_lb F ++ LA ++ LBL) sp (winVP F) m m2).
    { intros a Ha RC NX. split; [| intros X; apply WM12; exact X]. apply MU12. rewrite wa_unsigned by (clear - Ha; lia).
      unfold winVP, P_V_OFF in NX. cbn [outside].
      destruct RC as [RC|[[RC NS]|(b & Hb & Hr)]].
      - clear - RC NX SPS. repeat split; try exact I; lia.
      - clear - RC AL CE ALO LOC SPS. repeat split; try exact I; lia.
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (B1 & _ & _ & B4 & _).
        clear - Hr B1 B4 CE ALO LOC SPS. repeat split; try exact I; lia. }
    (* ---- len < 2^16 ; dsl_zalloc(V, len + 1) ---- *)
    eapply (A8P_cseg.csP_mid x1 x3 (Z_to_bv 64 RATP) x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc sp (ac_sp F + 520)
              _ m2 j len); [clear - TW0 TW2 CAPR; lia| exact CF2|].
    apply evt_done.
    unfold DslPrimD.dsl_dup. cbv beta zeta.
    lazymatch goal with |- implM _ ((if ?g then _ else _) _) _ _ _ => replace g with false end.
    2:{ symmetry. change (DslState.DSL_BUF_MAX DslZlib.Lz) with 65536%N. rewrite lengthN_length.
        apply orb_false_iff; split; [apply orb_false_iff; split|]; apply N.ltb_ge; clear - LR0; lia. }
    cbv iota.
    replace (lengthN lit + 1)%N with (Z.to_N (len + 1)).
    2:{ rewrite lengthN_length. unfold zlength in LENn. cbv delta [DslBytes.byte] in LENn |- *. clear - LENn TW0. lia. }
    eapply implMD_bind.
    { eapply (zalloc_siteP librep hp LR_FRAME MALLOC F dt st m2 (take_vmc c P capz) LA LBL errv (sp + -48) (len + 1) FR fc);
        [ exact AOK | exact V2 | exact SR | exact SW | exact CH2 | exact SCR2 | exact HP2 | exact LR2 | exact AEF2 | exact SO2 | exact PAY2 | exact CFG2
        | exact IB1 | rewrite KC; exact IB2 | rewrite KP; exact IB3 | exact ERR2 | exact UP2 | exact UR2 | exact MI2 | exact AUX2 | exact ST2
        | unfold P_ZALLOC_STACK, RMALLOC_STACK; clear - LOC; lia | clear - SPS; lia | clear - SP16; Z.div_mod_to_equations; lia
        | clear - TW0 TW2 CAPV; lia | exact FRM ]. }
    intros ok d9 st9 ms9 PO. cbv beta. apply implMD_ret.
    unfold zallocA_post in PO.
    destruct PO as (u0 & u1 & u2 & z0 & z1 & z2 & z3 & z4 & z5 & z6 & z7 & u3 & u4 & u5 & u6 & m3 & errv3 & -> & ZC & CASE).
    unfold wz in *.
    pose proof ZC as (MI3 & ST3 & ERR3 & AUX3 & SOE & AEF3 & SO3 & PAY3 & CFG3 & UP3 & UR3 & FRK & PR3 & RP3).
    assert (CF3 : A8P_cseg.cs_frameP x1 x8 x9 x18 sp m3 j (Z_to_bv 64 len)).
    { unfold A8P_cseg.cs_frameP in CF2 |- *. apply (FRK _ _ CF2); [clear; lia| cbn [cells_size csize Nat.add]; unfold P_V_OFF; clear - SPS; lia]. }
    assert (FRK13 : forall A0 cs, rw_cells psegs m A0 cs -> sp <= A0 -> A0 + Z.of_nat (cells_size cs) <= ac_sp F + 520 -> rw_cells psegs m3 A0 cs).
    { intros A0 cs H L1 L2. apply FRK; [| clear - L1; lia| unfold P_V_OFF; exact L2].
      eapply rw_cells_transport; [exact H| exact MU12| exact WM12|]. cbn [disjoint_from]. clear - L1 L2 SPS. repeat split; try exact I; lia. }
    pose proof (presP_trans F (winVP F) m m2 m3 PR12 PR3) as PR13.
    assert (RP23 : rpres (ac_lb F ++ LA ++ LBL) sp (winVP F) m2 m3).
    { eapply rpres_weaken; [exact RP3| clear; lia| intros b Hb; exact Hb|].
      intros a Xa. unfold vwin_al, P_V_OFF in Xa. unfold winVP, P_V_OFF. clear - Xa. lia. }
    pose proof (rpres_trans _ _ _ _ _ _ RP12 RP23) as RP13.
    destruct ok.
    - (* ======== granted: the copy into the zeroed block ======== *)
      destruct CASE as (p & A & Ed9 & Ea0 & BR & LOK & V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & LR3 & BP3). subst d9 z0.
      pose proof BR as (RA1 & RA2 & RA3 & RA4 & RA5).
      assert (APB : forall b, In b (ac_lb F ++ LA ++ LBL) -> blk_addr b + blk_size b <= A \/ A + (16 + (len + 1)) <= blk_addr b).
      { intros b Hb.
        assert (HbL : In b (ac_lb F ++ ((p, A, 16 + (len + 1)) :: LA) ++ LBL)).
        { apply in_app_or in Hb. destruct Hb as [Hb|Hb]; [apply in_or_app; left; exact Hb|]. apply in_or_app; right.
          apply in_app_or in Hb. destruct Hb as [Hb|Hb]; [apply in_or_app; left; right; exact Hb| apply in_or_app; right; exact Hb]. }
        assert (NE : blk_id (p, A, 16 + (len + 1)) <> blk_id b).
        { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP3) as ND. intros E.
          apply in_app_or in Hb. destruct Hb as [Hb|Hb].
          - symmetry in E.
            exact (nodup_map_split blk_id (ac_lb F) (((p, A, 16 + (len + 1)) :: LA) ++ LBL) b (p, A, 16 + (len + 1)) ND Hb
                     ltac:(apply in_or_app; left; left; reflexivity) E).
          - rewrite map_app in ND. cbn [map app] in ND. apply List.NoDup_app_remove_l in ND.
            apply NoDup_cons_iff in ND. destruct ND as [NI _].
            apply NI. rewrite E. apply in_map. exact Hb. }
        pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP3
                      ltac:(apply in_or_app; right; apply in_or_app; left; left; reflexivity) HbL NE) as DJ.
        cbn in DJ. clear - DJ. lia. }
      pose proof (APB (ac_buf F) INBL) as DJB.
      replace (Z.to_nat (len + 1)) with (Z.to_nat len + 1)%nat in BP3 by (clear - TW0; lia).
      destruct (cb_zero_snocO _ _ _ BP3) as [Cq1 Cq2].
      eapply (A8P_cseg.csP_copy x1 x3 (Z_to_bv 64 RATP) x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc sp (ac_sp F + 520) (ac_lo F)
                ltac:(try unfold zu64; clear - LOC SPS AAB AB47 ALO CE AL; lia) ltac:(try unfold zu64; clear - LOC SPS AAB AB47 ALO CE AL; lia) _ m3 j len (take_ptrP c P) (A + 16) (to_bytes lit) (repeat (Z_to_bv 8 0) (Z.to_nat len)));
        [ exact ST3 | exact CF3 | exact MI3 | clear - RA1; lia | clear - RA4 AH TW0; lia | clear - TW0 TW2 CAPR; lia
        | rewrite to_bytes_length; unfold zlength in LENn; cbv delta [DslBytes.byte] in LENn |- *; clear - LENn; lia
        | exact Cq1 | | left; clear - RA4 CE TW0; lia | ].
      { intros LP. destruct (SLICE2 LP) as (P1 & P2 & P3).
        unfold zlength in *. cbv delta [DslBytes.byte] in *.
        split; [unfold zu64; clear - P1 P2 PPOS PTOP AH TW0; lia|]. split; [clear - P2 PTOP AH; lia|]. split.
        - eapply rpres_bytes_at; [exact RP3| exact P3| |].
          + right; right. exists (ac_buf F). split; [exact INBL|]. rewrite to_bytes_length.
            clear - P1 P2 IB1 IB2 IB3 LENn. lia.
          + intros a Ha. unfold vwin_al, P_V_OFF. rewrite to_bytes_length in Ha.
            clear - Ha P2 PTOP CE ALO LENn. lia.
        - clear - DJB P1 P2 IB1 IB2 IB3 TW0. lia. }
      intros m4 w5 w6 w7 w11 w12 w13 w14 w15 w16 w17 w28 w29 w30 w31 MU4 WM4 MI4 ST4 DST4.
      assert (T4 : forall A0 cs, rw_cells psegs m3 A0 cs ->
                 (A0 + Z.of_nat (cells_size cs) <= A + 16 \/ A + 16 + len <= A0) -> rw_cells psegs m4 A0 cs).
      { intros A0 cs H D. eapply rw_cells_transport; [exact H| exact MU4| exact WM4|]. cbn [disjoint_from]. split; [exact D| exact I]. }
      assert (O4 : forall a, 0 <= a < 2^64 -> ~ (A + 16 <= a < A + 16 + len) -> m4 (wa a) = m3 (wa a)).
      { intros a Ha N. apply MU4. rewrite wa_unsigned by exact Ha. cbn [outside]. split; [exact N| exact I]. }
      assert (EL : map byte_of lit ++ repeatN 1 0 = lit ++ [0]) by (rewrite (DslPrimD.map_byte_of_id lit FBI); reflexivity).
      assert (ZB : zlength (lit ++ [0]) = len + 1)
        by (unfold zlength in *; cbv delta [DslBytes.byte] in *; rewrite length_app; cbn [length]; clear - LENn; lia).
      unfold cstrG_post. cbv beta zeta iota. rewrite EL.
      exists w5, w6, w7, (Z_to_bv 64 (A + 16)), w11, w12, w13, w14, w15, w16, w17, w28, w29, w30, w31, m4, errv3.
      rewrite !ZB.
      split; [reflexivity|].
      split.
      { split; [exact MI4|]. split; [exact ST4|].
        split; [apply (T4 _ _ ERR3); st4|].
        split. { eapply rauxv_ok_frame; [exact AUX3| exact MU4| exact WM4|]. constructor; [| constructor]. cbn [fst snd]. unfold RAUXV_CELL. lia. }
        split; [exact SOE|].
        split. { destruct AEF3 as (Q1 & Q2 & Q3 & rest & LRr & Q4). unfold aef_cells.
                 split; [apply (T4 _ _ Q1); st4|]. split; [apply (T4 _ _ Q2); st4|]. split; [apply (T4 _ _ Q3); st4|].
                 exists rest. split; [exact LRr|]. apply (T4 _ _ Q4).
                 lazymatch goal with |- context [Z.of_nat (cells_size [CB 4096 ?l])] => change (Z.of_nat (cells_size [CB 4096 l])) with 4096 end.
                 st4. }
        split. { eapply RDriver_ctx.stdout_file_munch; [exact MU4| exact WM4| | exact SO3]. intros a Ha. unfold RDriver_ctx.stdout_addr in Ha.
                 cbn [outside]. split; [| exact I]. clear - Ha RA5 TW0. lia. }
        split. { eapply bytes_at_transport; [exact PAY3| exact MU4|]. cbn [disjoint_from]. rewrite to_bytes_length, KP. unfold zlength in IB1, IB2, IB3.
                 cbv delta [DslBytes.byte] in *. split; [| exact I]. clear - DJB IB1 IB2 IB3 TW0. lia. }
        split. { eapply bytes_at_transport; [exact CFG3| exact MU4|]. cbn [disjoint_from]. rewrite to_bytes_length, KC. unfold zlength in IB1, IB2, IB3.
                 cbv delta [DslBytes.byte] in *. split; [| exact I]. clear - DJB IB1 IB2 IB3 TW0. lia. }
        split. { destruct UP3 as [U1 U2]. split; [apply (T4 _ _ U1); st4| apply (T4 _ _ U2); st4]. }
        split. { unfold prelro_cells0, PRELRO_LO, PRELRO_HI in *. intros a Ha. rewrite <- (UR3 a Ha). apply MU4. try unfold wz.
                 first [rewrite unsigned_lit by lia | rewrite wa_unsigned by lia]. cbn [outside]. split; [| exact I]. clear - Ha RA5 TW0. lia. }
        split. { intros A0 cs H L1 L2. unfold P_V_OFF in L2. apply (T4 _ _ (FRK13 A0 cs H L1 L2)). right. clear - L1 RA4 CE LOC. lia. }
        split. { eapply presP_trans; [exact PR13|].
                 intros a Ha HC. split; [| intros X; apply WM4; exact X]. apply (O4 a Ha).
                 unfold pclient, winVP, plib_w, GLOBALS_TOP, PRELRO_LO, P_V_OFF in HC. cbv beta in HC.
                 destruct HC as [[H1 H2]|[(b & Hb & Hr)|[HC NU]]].
                 - clear - H1 RA4 CE ALO. lia.
                 - pose proof (APB b (in_or_app _ _ _ (or_introl Hb))) as D. clear - Hr D. lia.
                 - clear - HC RA5 TW0. lia. }
        eapply rpres_trans; [exact RP13|].
        intros a Ha RC NX. split; [| intros X; apply WM4; exact X]. apply (O4 a Ha).
        destruct RC as [RC|[[RC NS]|(b & Hb & Hr)]].
        - clear - RC RA4 CE LOC. lia.
        - clear - RC RA5 TW0. lia.
        - pose proof (APB b Hb) as D. clear - Hr D. lia. }
      split; [exact SR|]. split; [exact SW|]. split; [exact SK|]. split; [exact MF|]. split; [exact DI'|].
      exists p, A.
      split; [reflexivity|]. split; [reflexivity|]. split; [exact BR|]. split; [exact LOK|].
      split. { unfold VAT in V3 |- *. apply (T4 _ _ V3). rewrite VmCells.vcells_size. unfold VSIZE, P_V_OFF. right. clear - RA4 CE ALO. lia. }
      split; [exact REL3|]. split; [exact WF3|].
      split. { pose proof (zgrant_fields dt p (16 + (len + 1))) as (EA1 & _). rewrite EA1 in CH3 |- *. cbn [arena_chain] in CH3 |- *.
               destruct CH3 as (C1 & C2 & C3 & AP & TR & next & HC & CH3').
               split; [exact C1|]. split; [exact C2|]. split; [exact C3|]. split; [exact AP|]. split; [exact TR|]. exists next. split.
               - apply (T4 _ _ HC). left. cbn [cells_size csize Nat.add]. clear. lia.
               - eapply arena_chain_keep; [| exact CH3']. intros b0 A0 cs Hb Ba Bb H. apply (T4 _ _ H).
                 pose proof (APB b0 ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as D. clear - D Ba Bb TW0. lia. }
      split. { destruct SCR3 as (T1 & T2 & T3 & T5 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
               assert (INL : forall b0, In b0 [(p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] -> In b0 (ac_lb F ++ LA ++ LBL)).
               { intros b0 Hb. apply in_or_app. right. apply in_or_app. left. destruct LA0 as [|x LA0']; cbn in ELA.
                 - injection ELA as E1' E2' E3' E4'. rewrite E4'. exact Hb.
                 - injection ELA as E1' E2'. rewrite E2'. apply in_or_app. right. right. exact Hb. }
               unfold scratch_ok. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T5|].
               exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|].
               split; [apply (T4 _ _ SCC); st4|].
               assert (IN1 : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL)) by (apply INL; cbn; tauto).
               assert (IN2 : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL)) by (apply INL; cbn; tauto).
               assert (IN3 : In (p3, A3, 32784) (ac_lb F ++ LA ++ LBL)) by (apply INL; cbn; tauto).
               split. { apply (T4 _ _ J1). change (Z.of_nat (cells_size [CB 8192 j1])) with 8192.
                        pose proof (APB (p1, A1, 8208) IN1) as D. cbn in D. clear - D TW0. lia. }
               split. { apply (T4 _ _ J2). change (Z.of_nat (cells_size [CB 16384 j2])) with 16384.
                        pose proof (APB (p2, A2, 16400) IN2) as D. cbn in D. clear - D TW0. lia. }
               apply (T4 _ _ J3). change (Z.of_nat (cells_size [CB 32768 j3])) with 32768.
               pose proof (APB (p3, A3, 32784) IN3) as D. cbn in D. clear - D TW0. lia. }
      split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP3| exact MU4| exact WM4|]. constructor; [| constructor].
               right; right. exists (p, A, 16 + (len + 1)). split; [apply in_or_app; right; apply in_or_app; left; left; reflexivity|].
               cbn [blk_addr blk_size fst snd]. clear - TW0. lia. }
      split. { apply (LR_FRAME m3 m4 dt (pws (take_vmc c P capz)) LA LBL LR3); [| eapply arena_chain_blocks_of; exact CH2].
               intros a Ha.
               assert (R : 0 <= a < 2^64 /\ ~ (A + 16 <= a < A + 16 + len)).
               { unfold PLIB_W_LO, PLIB_W_HI in Ha. destruct Ha as [(b0 & Hb & Hr)|[(b0 & Hb & Hr)|Ha]].
                 - assert (HbL : In b0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact Hb).
                   pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 HbL) as (Q1 & _ & _ & Q4 & _). pose proof (APB b0 HbL) as D.
                   clear - Hr Q1 Q4 D AH. lia.
                 - apply In_lib_arena in Hb.
                   assert (HbL : In b0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
                   pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 HbL) as (Q1 & _ & _ & Q4 & _). pose proof (APB b0 HbL) as D.
                   clear - Hr Q1 Q4 D AH. lia.
                 - clear - Ha RA5 TW0. lia. }
               destruct R as [Ra Rn]. exact (O4 a Ra Rn). }
      split. { assert (Cq2' : rw_cells psegs m4 (A + 16 + Z.of_nat (Z.to_nat len)) [CB 1 [Z_to_bv 8 0]]).
               { apply (T4 _ _ Cq2). right. clear - TW0. lia. }
               assert (LL : length (to_bytes lit) = Z.to_nat len)
                 by (rewrite to_bytes_length; unfold zlength in LENn; cbv delta [DslBytes.byte] in LENn |- *; clear - LENn; lia).
               pose proof (cb_snocO m4 (A + 16) (Z.to_nat len) (to_bytes lit) (Z_to_bv 8 0) LL DST4 Cq2') as CL.
               lazymatch goal with
               | |- rw_cells _ _ _ [CB ?n ?l] =>
                   replace l with (to_bytes lit ++ [Z_to_bv 8 0]) by (unfold to_bytes; rewrite map_app; reflexivity);
                   replace n with (length (to_bytes lit ++ [Z_to_bv 8 0])) by (rewrite !length_app, to_bytes_length; reflexivity)
               end.
               exact CL. }
      split; [clear - TW0 TW2 CAPV; lia|].
      split; [apply Forall_app; split; [exact FBI| constructor; [clear; lia| constructor]]|].
      apply in_or_app. right. left. reflexivity.
    - (* ======== refused: NULL ======== *)
      destruct CASE as (Ed9 & Ea0 & V3 & CH3 & SCR3 & HP3 & LR3). subst d9 z0.
      eapply (A8P_cseg.csP_null x1 x3 (Z_to_bv 64 RATP) x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc sp (ac_sp F + 520) (ac_lo F)
                ltac:(clear - LOC; lia)); [exact ST3| exact CF3| exact MI3|].
      intros m' -> STs.
      unfold cstrG_post. cbv beta zeta iota.
      exists u0, u1, u2, (Z_to_bv 64 0), z1, z2, z3, z4, z5, z6, z7, u3, u4, u5, u6, m3, errv3.
      split; [reflexivity|].
      split.
      { split; [exact MI3|]. split; [exact STs|]. split; [exact ERR3|]. split; [exact AUX3|]. split; [exact SOE|].
        split; [exact AEF3|]. split; [exact SO3|]. split; [exact PAY3|]. split; [exact CFG3|]. split; [exact UP3|]. split; [exact UR3|].
        split; [unfold P_V_OFF; exact FRK13|]. split; [exact PR13| exact RP13]. }
      split; [exact SR|]. split; [exact SW|]. split; [exact SK|]. split; [exact MF|]. split; [exact DI'|].
      split; [reflexivity|]. split; [reflexivity|]. split; [exact V3|]. split; [exact CH3|]. split; [exact SCR3|]. split; [exact HP3| exact LR3].
  Qed.
End CstrSiteProof.
