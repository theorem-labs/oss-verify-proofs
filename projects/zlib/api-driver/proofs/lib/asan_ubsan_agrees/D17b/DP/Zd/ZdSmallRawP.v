(*         (Part D, ZD_P_SMALLS,           ): raw walks of deflateTune and deflateSetHeader on the set-16 PLAIN image,
   the twin of                   (            's;                              ). The plain code is U's without the
   two alignment traps, and both tails start at + 0x54. The statements of ZdStmt2DP follow from these plus the
   representation (ZdSmallP). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.   (* the P build's address table: qualified names only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (* addr! : compound table addresses *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.   (* image free: br_t / br_f, sx32_small *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRawU.   (* image-free names, imported by name *)
Import ZdRawU(dstatus_ok).
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import ZdRawP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac dst_in := unfold dstatus_ok; cbn [In]; solve [ repeat (first [ left; reflexivity | right ]) ].   (*           (G08 speed): decide dstatus_ok of a literal without tauto over the context *)
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** deflateTune(strm, good_length, max_lazy, nice_length, max_chain) *)

(** the accepted return: Z_OK, the four fields stored (uInt good / lazy / chain and int nice: the low 32 bits) *)
Definition dtune_post (F : bvmap 5 word) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (s good lazy nice chain : Z)
    (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0' t1' t2' a1 a2 a3 a4 a5 a6 a7 t3' t4' t5' t6' : word) (fc' : bv 32) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (ret_pc ra) fc' None m' (seg_rom psegs)
    /\ frm0 fc'
    /\ munch [(s + AddrP.o_deflate_state__max_chain_length, s + AddrP.o_deflate_state__max_chain_length + 4);
              (s + AddrP.o_deflate_state__max_lazy_match, s + AddrP.o_deflate_state__max_lazy_match + 4);
              (s + AddrP.o_deflate_state__good_match, s + AddrP.o_deflate_state__good_match + 4);
              (s + AddrP.o_deflate_state__nice_match, s + AddrP.o_deflate_state__nice_match + 4)] m m'
    /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ rw_cells psegs m' (s + AddrP.o_deflate_state__max_chain_length) [C4 (Z_to_bv 64 chain)]
    /\ rw_cells psegs m' (s + AddrP.o_deflate_state__max_lazy_match) [C4 (Z_to_bv 64 lazy)]
    /\ rw_cells psegs m' (s + AddrP.o_deflate_state__good_match) [C4 (Z_to_bv 64 good)]
    /\ rw_cells psegs m' (s + AddrP.o_deflate_state__nice_match) [C4 (Z_to_bv 64 nice)].

Lemma deflateTune_raw : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv s st good lazy nice chain : Z) (za zf jc jl jg jn : word),
  mem_inv psegs m -> frm0 fc ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> dstatus_ok st ->
  rw_cells psegs m (s + AddrP.o_deflate_state__max_chain_length) [C4 jc] ->
  rw_cells psegs m (s + AddrP.o_deflate_state__max_lazy_match) [C4 jl] ->
  rw_cells psegs m (s + AddrP.o_deflate_state__good_match) [C4 jg] ->
  rw_cells psegs m (s + AddrP.o_deflate_state__nice_match) [C4 jn] ->
  evt psegs (dtune_post F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s good lazy nice chain m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 good) (Z_to_bv 64 lazy) (Z_to_bv 64 nice)
             (Z_to_bv 64 chain) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateTune) fc None m (seg_rom psegs)).
Proof.
  intros until jn. intros MI FRM PVR PVH PV8 SR SH S8 ZA ZAN ZF ZFN SC SS SST SOK HC HL HG HN.
  pose proof (munch_refl [(s + 188, s + 188 + 4); (s + 192, s + 192 + 4); (s + 204, s + 204 + 4); (s + 208, s + 208 + 4)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  assert (STR : -2^31 <= st < 2^31) by (unfold dstatus_ok in SOK; cbn in SOK; lia).
  (* mv a5,a0 ; li a0,-2 ; beqz strm *)
  zstep. zstep. zstep. br_f B0. try clear B0.
  (* ld zalloc ; beqz ; ld zfree ; beqz *)
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  (* ld state ; beqz *)
  zstep. zstep. br_f B4. try clear B4.
  (* ld s->strm ; beq strm *)
  zstep. zstep. br_t B6. try clear B6.
  (* lw status ; addi -57 ; li 56 ; bltu *)
  zstep. rewrite (sx32_small st) by lia.
  assert (TAIL : forall (a5' a7' t0' : word),
    evt psegs (dtune_post F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s good lazy nice chain m)
      (MS (mkR ra sp gp tp t0' t1 t2 s0 s1 (Z_to_bv 64 (-2)) (Z_to_bv 64 good) (Z_to_bv 64 lazy) (Z_to_bv 64 nice)
               (Z_to_bv 64 chain) a5' (Z_to_bv 64 s) a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrP.f_deflateTune + 0x54))) fc None m (seg_rom psegs))).
  { intros a5' a7' t0'.
    (* li a0,0 ; four sw ; ret *)
    do 6 zstep.
    apply evt_done. unfold dtune_post. do 16 eexists. split; [unfold mkR; reflexivity|].
    repeat match goal with |- _ /\ _ => split end; try eassumption. }
  unfold dstatus_ok in SOK. cbn [In] in SOK.
  destruct SOK as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; subst st.
  (* INIT 42: out of the bitmask's range: not 666, is 42, j *)
  1: { zstep. zstep. zstep. br_t B7. try clear B7. zstep. zstep. br_f B8. try clear B8.
       zstep. zstep. br_f B9. try clear B9. zstep. apply TAIL. }
  (* FINISH 666 *)
  7: { zstep. zstep. zstep. br_t B7. try clear B7. zstep. zstep. br_t B8. try clear B8. apply TAIL. }
  (* GZIP 57 .. BUSY 113: the rodata bitmask has the bit set *)
  all: zstep; zstep; zstep; br_f B7; try clear B7;
       zstep; zstep; zstep; zstep; zstep; br_f B8; try clear B8; apply TAIL.
Qed.

(** the state checks every small call opens with (deflateStateCheck, then the status tests in deflatePending's
    order), on a rejected status: back at ra with Z_STREAM_ERROR, nothing written (ZdRawP.dpend_bad_post). [entry] is
    the call's entry; the four argument registers are free *)
Ltac bf := let K := fresh "B" in br_f K; try clear K.
Ltac bt := let K := fresh "B" in br_t K; try clear K.
Ltac bfby tac := let K := fresh "B" in br_f_by K ltac:(tac K); try clear K.

Ltac small_bad_walk st NOK FRM :=
  idtac;
  zstep; zstep; zstep; bf;
  zstep; zstep; bf;
  zstep; zstep; bf;
  zstep; zstep; bf;
  zstep; zstep; bt;
  zstep; rewrite (sx32_small st) by lia;
  let N42 := fresh "N42" in let N666 := fresh "N666" in
  assert (N42 : st <> 42) by (intros ->; apply NOK; cbn; tauto);
  assert (N666 : st <> 666) by (intros ->; apply NOK; cbn; tauto);
  zstep; zstep; zstep;
  let L57 := fresh "L57" in let H113 := fresh "H113" in
  destruct (Z_le_dec 57 st) as [L57|L57]; [destruct (Z_le_dec st 113) as [H113|H113]|];
  [ bf;
    let HIN := fresh "HIN" in
    assert (HIN : In st (map (fun k => 57 + Z.of_nat k) (seq 0 57)))
      by (apply in_map_iff; exists (Z.to_nat (st - 57)); split; [lia|]; apply in_seq; lia);
    vm_compute in HIN;
    repeat destruct HIN as [<-|HIN];
    try contradiction;
    try (exfalso; apply NOK; cbn; tauto);
    zstep; zstep; zstep; zstep; zstep; bt;
    zstep; zstep; bf; zstep; zstep; bt;
    zstep; apply evt_done; unfold dpend_bad_post; do 15 eexists; (split; [unfold mkR; reflexivity| exact FRM])
  | bt;
    zstep; zstep; bf; zstep; zstep; bt;
    zstep; apply evt_done; unfold dpend_bad_post; do 15 eexists; (split; [unfold mkR; reflexivity| exact FRM])
  | bt;
    zstep; zstep; bf; zstep; zstep; bt;
    zstep; apply evt_done; unfold dpend_bad_post; do 15 eexists; (split; [unfold mkR; reflexivity| exact FRM]) ].

(*           (G08 speed, ENGINE-QED cut of deflateTune_bad): deflateTune_bad restated with ONE more premise, the status range, LAST
   (11 parts covering every st; p1 .. p10 split only their own range of the jump table);
   deflateTune_bad itself keeps its statement and is proved from them below *)
Lemma deflateTune_bad_p0 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv s st : Z) (za zf : word),
  mem_inv psegs m -> frm0 fc ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  (st < 57 \/ 113 < st) ->
  evt psegs (dpend_bad_post F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateTune) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI FRM PVR PVH PV8 SR SH S8 ZA ZAN ZF ZFN SC SS SST NOK STR RNG.
  (*           (G08 speed): small_bad_walk's steps as sentences (the same tactics; dst_in for cbn; tauto) *)
  zstep. zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bt.
  zstep. rewrite (sx32_small st) by lia.
  assert (N42 : st <> 42) by (intros ->; apply NOK; dst_in).
  assert (N666 : st <> 666) by (intros ->; apply NOK; dst_in).
  zstep. zstep. zstep.
  destruct (Z_le_dec 57 st) as [L57|L57]; [destruct (Z_le_dec st 113) as [H113|H113]|].
  1: exfalso; clear - L57 H113 RNG; lia.
  all: bt; zstep; zstep; bf; zstep; zstep; bt; zstep; apply evt_done; unfold dpend_bad_post; do 15 eexists; (split; [unfold mkR; reflexivity| exact FRM]).
Qed.

Lemma deflateTune_bad_p1 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv s st : Z) (za zf : word),
  mem_inv psegs m -> frm0 fc ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  57 <= st <= 63 ->
  evt psegs (dpend_bad_post F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateTune) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI FRM PVR PVH PV8 SR SH S8 ZA ZAN ZF ZFN SC SS SST NOK STR RNG.
  (*           (G08 speed): small_bad_walk's steps as sentences (the same tactics; dst_in for cbn; tauto) *)
  zstep. zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bt.
  zstep. rewrite (sx32_small st) by lia.
  assert (N42 : st <> 42) by (intros ->; apply NOK; dst_in).
  assert (N666 : st <> 666) by (intros ->; apply NOK; dst_in).
  zstep. zstep. zstep.
  destruct (Z_le_dec 57 st) as [L57|L57]; [destruct (Z_le_dec st 113) as [H113|H113]|].
  2: exfalso; clear - H113 RNG; lia.
  2: exfalso; clear - L57 RNG; lia.
  bf.
  assert (HIN : In st (map (fun k => 57 + Z.of_nat k) (seq 0 7)))
    by (apply in_map_iff; exists (Z.to_nat (st - 57)); split; [lia|]; apply in_seq; lia).
  vm_compute in HIN.
  repeat destruct HIN as [<-|HIN]; try contradiction; try (exfalso; apply NOK; dst_in).
  1-3: zstep; zstep; zstep; zstep; zstep; bt; zstep; zstep; bf; zstep; zstep; bt; zstep; apply evt_done; unfold dpend_bad_post; do 15 eexists; (split; [unfold mkR; reflexivity| exact FRM]).
  all: zstep; zstep; zstep; zstep; zstep; bt; zstep; zstep; bf; zstep; zstep; bt; zstep; apply evt_done; unfold dpend_bad_post; do 15 eexists; (split; [unfold mkR; reflexivity| exact FRM]).
Qed.

Lemma deflateTune_bad_p2 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv s st : Z) (za zf : word),
  mem_inv psegs m -> frm0 fc ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  64 <= st <= 69 ->
  evt psegs (dpend_bad_post F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateTune) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI FRM PVR PVH PV8 SR SH S8 ZA ZAN ZF ZFN SC SS SST NOK STR RNG.
  (*           (G08 speed): small_bad_walk's steps as sentences (the same tactics; dst_in for cbn; tauto) *)
  zstep. zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bt.
  zstep. rewrite (sx32_small st) by lia.
  assert (N42 : st <> 42) by (intros ->; apply NOK; dst_in).
  assert (N666 : st <> 666) by (intros ->; apply NOK; dst_in).
  zstep. zstep. zstep.
  destruct (Z_le_dec 57 st) as [L57|L57]; [destruct (Z_le_dec st 113) as [H113|H113]|].
  2: exfalso; clear - H113 RNG; lia.
  2: exfalso; clear - L57 RNG; lia.
  bf.
  assert (HIN : In st (map (fun k => 64 + Z.of_nat k) (seq 0 6)))
    by (apply in_map_iff; exists (Z.to_nat (st - 64)); split; [lia|]; apply in_seq; lia).
  vm_compute in HIN.
  repeat destruct HIN as [<-|HIN]; try contradiction; try (exfalso; apply NOK; dst_in).
  1-3: zstep; zstep; zstep; zstep; zstep; bt; zstep; zstep; bf; zstep; zstep; bt; zstep; apply evt_done; unfold dpend_bad_post; do 15 eexists; (split; [unfold mkR; reflexivity| exact FRM]).
  all: zstep; zstep; zstep; zstep; zstep; bt; zstep; zstep; bf; zstep; zstep; bt; zstep; apply evt_done; unfold dpend_bad_post; do 15 eexists; (split; [unfold mkR; reflexivity| exact FRM]).
Qed.

Lemma deflateTune_bad_p3 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv s st : Z) (za zf : word),
  mem_inv psegs m -> frm0 fc ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  70 <= st <= 75 ->
  evt psegs (dpend_bad_post F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateTune) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI FRM PVR PVH PV8 SR SH S8 ZA ZAN ZF ZFN SC SS SST NOK STR RNG.
  (*           (G08 speed): small_bad_walk's steps as sentences (the same tactics; dst_in for cbn; tauto) *)
  zstep. zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bt.
  zstep. rewrite (sx32_small st) by lia.
  assert (N42 : st <> 42) by (intros ->; apply NOK; dst_in).
  assert (N666 : st <> 666) by (intros ->; apply NOK; dst_in).
  zstep. zstep. zstep.
  destruct (Z_le_dec 57 st) as [L57|L57]; [destruct (Z_le_dec st 113) as [H113|H113]|].
  2: exfalso; clear - H113 RNG; lia.
  2: exfalso; clear - L57 RNG; lia.
  bf.
  assert (HIN : In st (map (fun k => 70 + Z.of_nat k) (seq 0 6)))
    by (apply in_map_iff; exists (Z.to_nat (st - 70)); split; [lia|]; apply in_seq; lia).
  vm_compute in HIN.
  repeat destruct HIN as [<-|HIN]; try contradiction; try (exfalso; apply NOK; dst_in).
  1-3: zstep; zstep; zstep; zstep; zstep; bt; zstep; zstep; bf; zstep; zstep; bt; zstep; apply evt_done; unfold dpend_bad_post; do 15 eexists; (split; [unfold mkR; reflexivity| exact FRM]).
  all: zstep; zstep; zstep; zstep; zstep; bt; zstep; zstep; bf; zstep; zstep; bt; zstep; apply evt_done; unfold dpend_bad_post; do 15 eexists; (split; [unfold mkR; reflexivity| exact FRM]).
Qed.

Lemma deflateTune_bad_p4 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv s st : Z) (za zf : word),
  mem_inv psegs m -> frm0 fc ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  76 <= st <= 81 ->
  evt psegs (dpend_bad_post F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateTune) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI FRM PVR PVH PV8 SR SH S8 ZA ZAN ZF ZFN SC SS SST NOK STR RNG.
  (*           (G08 speed): small_bad_walk's steps as sentences (the same tactics; dst_in for cbn; tauto) *)
  zstep. zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bt.
  zstep. rewrite (sx32_small st) by lia.
  assert (N42 : st <> 42) by (intros ->; apply NOK; dst_in).
  assert (N666 : st <> 666) by (intros ->; apply NOK; dst_in).
  zstep. zstep. zstep.
  destruct (Z_le_dec 57 st) as [L57|L57]; [destruct (Z_le_dec st 113) as [H113|H113]|].
  2: exfalso; clear - H113 RNG; lia.
  2: exfalso; clear - L57 RNG; lia.
  bf.
  assert (HIN : In st (map (fun k => 76 + Z.of_nat k) (seq 0 6)))
    by (apply in_map_iff; exists (Z.to_nat (st - 76)); split; [lia|]; apply in_seq; lia).
  vm_compute in HIN.
  repeat destruct HIN as [<-|HIN]; try contradiction; try (exfalso; apply NOK; dst_in).
  1-3: zstep; zstep; zstep; zstep; zstep; bt; zstep; zstep; bf; zstep; zstep; bt; zstep; apply evt_done; unfold dpend_bad_post; do 15 eexists; (split; [unfold mkR; reflexivity| exact FRM]).
  all: zstep; zstep; zstep; zstep; zstep; bt; zstep; zstep; bf; zstep; zstep; bt; zstep; apply evt_done; unfold dpend_bad_post; do 15 eexists; (split; [unfold mkR; reflexivity| exact FRM]).
Qed.

Lemma deflateTune_bad_p5 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv s st : Z) (za zf : word),
  mem_inv psegs m -> frm0 fc ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  82 <= st <= 87 ->
  evt psegs (dpend_bad_post F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateTune) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI FRM PVR PVH PV8 SR SH S8 ZA ZAN ZF ZFN SC SS SST NOK STR RNG.
  (*           (G08 speed): small_bad_walk's steps as sentences (the same tactics; dst_in for cbn; tauto) *)
  zstep. zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bt.
  zstep. rewrite (sx32_small st) by lia.
  assert (N42 : st <> 42) by (intros ->; apply NOK; dst_in).
  assert (N666 : st <> 666) by (intros ->; apply NOK; dst_in).
  zstep. zstep. zstep.
  destruct (Z_le_dec 57 st) as [L57|L57]; [destruct (Z_le_dec st 113) as [H113|H113]|].
  2: exfalso; clear - H113 RNG; lia.
  2: exfalso; clear - L57 RNG; lia.
  bf.
  assert (HIN : In st (map (fun k => 82 + Z.of_nat k) (seq 0 6)))
    by (apply in_map_iff; exists (Z.to_nat (st - 82)); split; [lia|]; apply in_seq; lia).
  vm_compute in HIN.
  repeat destruct HIN as [<-|HIN]; try contradiction; try (exfalso; apply NOK; dst_in).
  1-3: zstep; zstep; zstep; zstep; zstep; bt; zstep; zstep; bf; zstep; zstep; bt; zstep; apply evt_done; unfold dpend_bad_post; do 15 eexists; (split; [unfold mkR; reflexivity| exact FRM]).
  all: zstep; zstep; zstep; zstep; zstep; bt; zstep; zstep; bf; zstep; zstep; bt; zstep; apply evt_done; unfold dpend_bad_post; do 15 eexists; (split; [unfold mkR; reflexivity| exact FRM]).
Qed.

Lemma deflateTune_bad_p6 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv s st : Z) (za zf : word),
  mem_inv psegs m -> frm0 fc ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  88 <= st <= 93 ->
  evt psegs (dpend_bad_post F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateTune) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI FRM PVR PVH PV8 SR SH S8 ZA ZAN ZF ZFN SC SS SST NOK STR RNG.
  (*           (G08 speed): small_bad_walk's steps as sentences (the same tactics; dst_in for cbn; tauto) *)
  zstep. zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bt.
  zstep. rewrite (sx32_small st) by lia.
  assert (N42 : st <> 42) by (intros ->; apply NOK; dst_in).
  assert (N666 : st <> 666) by (intros ->; apply NOK; dst_in).
  zstep. zstep. zstep.
  destruct (Z_le_dec 57 st) as [L57|L57]; [destruct (Z_le_dec st 113) as [H113|H113]|].
  2: exfalso; clear - H113 RNG; lia.
  2: exfalso; clear - L57 RNG; lia.
  bf.
  assert (HIN : In st (map (fun k => 88 + Z.of_nat k) (seq 0 6)))
    by (apply in_map_iff; exists (Z.to_nat (st - 88)); split; [lia|]; apply in_seq; lia).
  vm_compute in HIN.
  repeat destruct HIN as [<-|HIN]; try contradiction; try (exfalso; apply NOK; dst_in).
  1-3: zstep; zstep; zstep; zstep; zstep; bt; zstep; zstep; bf; zstep; zstep; bt; zstep; apply evt_done; unfold dpend_bad_post; do 15 eexists; (split; [unfold mkR; reflexivity| exact FRM]).
  all: zstep; zstep; zstep; zstep; zstep; bt; zstep; zstep; bf; zstep; zstep; bt; zstep; apply evt_done; unfold dpend_bad_post; do 15 eexists; (split; [unfold mkR; reflexivity| exact FRM]).
Qed.

Lemma deflateTune_bad_p7 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv s st : Z) (za zf : word),
  mem_inv psegs m -> frm0 fc ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  94 <= st <= 99 ->
  evt psegs (dpend_bad_post F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateTune) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI FRM PVR PVH PV8 SR SH S8 ZA ZAN ZF ZFN SC SS SST NOK STR RNG.
  (*           (G08 speed): small_bad_walk's steps as sentences (the same tactics; dst_in for cbn; tauto) *)
  zstep. zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bt.
  zstep. rewrite (sx32_small st) by lia.
  assert (N42 : st <> 42) by (intros ->; apply NOK; dst_in).
  assert (N666 : st <> 666) by (intros ->; apply NOK; dst_in).
  zstep. zstep. zstep.
  destruct (Z_le_dec 57 st) as [L57|L57]; [destruct (Z_le_dec st 113) as [H113|H113]|].
  2: exfalso; clear - H113 RNG; lia.
  2: exfalso; clear - L57 RNG; lia.
  bf.
  assert (HIN : In st (map (fun k => 94 + Z.of_nat k) (seq 0 6)))
    by (apply in_map_iff; exists (Z.to_nat (st - 94)); split; [lia|]; apply in_seq; lia).
  vm_compute in HIN.
  repeat destruct HIN as [<-|HIN]; try contradiction; try (exfalso; apply NOK; dst_in).
  1-3: zstep; zstep; zstep; zstep; zstep; bt; zstep; zstep; bf; zstep; zstep; bt; zstep; apply evt_done; unfold dpend_bad_post; do 15 eexists; (split; [unfold mkR; reflexivity| exact FRM]).
  all: zstep; zstep; zstep; zstep; zstep; bt; zstep; zstep; bf; zstep; zstep; bt; zstep; apply evt_done; unfold dpend_bad_post; do 15 eexists; (split; [unfold mkR; reflexivity| exact FRM]).
Qed.

Lemma deflateTune_bad_p8 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv s st : Z) (za zf : word),
  mem_inv psegs m -> frm0 fc ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  100 <= st <= 105 ->
  evt psegs (dpend_bad_post F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateTune) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI FRM PVR PVH PV8 SR SH S8 ZA ZAN ZF ZFN SC SS SST NOK STR RNG.
  (*           (G08 speed): small_bad_walk's steps as sentences (the same tactics; dst_in for cbn; tauto) *)
  zstep. zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bt.
  zstep. rewrite (sx32_small st) by lia.
  assert (N42 : st <> 42) by (intros ->; apply NOK; dst_in).
  assert (N666 : st <> 666) by (intros ->; apply NOK; dst_in).
  zstep. zstep. zstep.
  destruct (Z_le_dec 57 st) as [L57|L57]; [destruct (Z_le_dec st 113) as [H113|H113]|].
  2: exfalso; clear - H113 RNG; lia.
  2: exfalso; clear - L57 RNG; lia.
  bf.
  assert (HIN : In st (map (fun k => 100 + Z.of_nat k) (seq 0 6)))
    by (apply in_map_iff; exists (Z.to_nat (st - 100)); split; [lia|]; apply in_seq; lia).
  vm_compute in HIN.
  repeat destruct HIN as [<-|HIN]; try contradiction; try (exfalso; apply NOK; dst_in).
  1-3: zstep; zstep; zstep; zstep; zstep; bt; zstep; zstep; bf; zstep; zstep; bt; zstep; apply evt_done; unfold dpend_bad_post; do 15 eexists; (split; [unfold mkR; reflexivity| exact FRM]).
  all: zstep; zstep; zstep; zstep; zstep; bt; zstep; zstep; bf; zstep; zstep; bt; zstep; apply evt_done; unfold dpend_bad_post; do 15 eexists; (split; [unfold mkR; reflexivity| exact FRM]).
Qed.

Lemma deflateTune_bad_p9 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv s st : Z) (za zf : word),
  mem_inv psegs m -> frm0 fc ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  106 <= st <= 109 ->
  evt psegs (dpend_bad_post F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateTune) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI FRM PVR PVH PV8 SR SH S8 ZA ZAN ZF ZFN SC SS SST NOK STR RNG.
  (*           (G08 speed): small_bad_walk's steps as sentences (the same tactics; dst_in for cbn; tauto) *)
  zstep. zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bt.
  zstep. rewrite (sx32_small st) by lia.
  assert (N42 : st <> 42) by (intros ->; apply NOK; dst_in).
  assert (N666 : st <> 666) by (intros ->; apply NOK; dst_in).
  zstep. zstep. zstep.
  destruct (Z_le_dec 57 st) as [L57|L57]; [destruct (Z_le_dec st 113) as [H113|H113]|].
  2: exfalso; clear - H113 RNG; lia.
  2: exfalso; clear - L57 RNG; lia.
  bf.
  assert (HIN : In st (map (fun k => 106 + Z.of_nat k) (seq 0 4)))
    by (apply in_map_iff; exists (Z.to_nat (st - 106)); split; [lia|]; apply in_seq; lia).
  vm_compute in HIN.
  repeat destruct HIN as [<-|HIN]; try contradiction; try (exfalso; apply NOK; dst_in).
  1-3: zstep; zstep; zstep; zstep; zstep; bt; zstep; zstep; bf; zstep; zstep; bt; zstep; apply evt_done; unfold dpend_bad_post; do 15 eexists; (split; [unfold mkR; reflexivity| exact FRM]).
  all: zstep; zstep; zstep; zstep; zstep; bt; zstep; zstep; bf; zstep; zstep; bt; zstep; apply evt_done; unfold dpend_bad_post; do 15 eexists; (split; [unfold mkR; reflexivity| exact FRM]).
Qed.

Lemma deflateTune_bad_p10 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv s st : Z) (za zf : word),
  mem_inv psegs m -> frm0 fc ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  110 <= st <= 113 ->
  evt psegs (dpend_bad_post F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateTune) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI FRM PVR PVH PV8 SR SH S8 ZA ZAN ZF ZFN SC SS SST NOK STR RNG.
  (*           (G08 speed): small_bad_walk's steps as sentences (the same tactics; dst_in for cbn; tauto) *)
  zstep. zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bt.
  zstep. rewrite (sx32_small st) by lia.
  assert (N42 : st <> 42) by (intros ->; apply NOK; dst_in).
  assert (N666 : st <> 666) by (intros ->; apply NOK; dst_in).
  zstep. zstep. zstep.
  destruct (Z_le_dec 57 st) as [L57|L57]; [destruct (Z_le_dec st 113) as [H113|H113]|].
  2: exfalso; clear - H113 RNG; lia.
  2: exfalso; clear - L57 RNG; lia.
  bf.
  assert (HIN : In st (map (fun k => 110 + Z.of_nat k) (seq 0 4)))
    by (apply in_map_iff; exists (Z.to_nat (st - 110)); split; [lia|]; apply in_seq; lia).
  vm_compute in HIN.
  repeat destruct HIN as [<-|HIN]; try contradiction; try (exfalso; apply NOK; dst_in).
  all: zstep; zstep; zstep; zstep; zstep; bt; zstep; zstep; bf; zstep; zstep; bt; zstep; apply evt_done; unfold dpend_bad_post; do 15 eexists; (split; [unfold mkR; reflexivity| exact FRM]).
Qed.

Lemma deflateTune_bad : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv s st : Z) (za zf : word),
  mem_inv psegs m -> frm0 fc ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  evt psegs (dpend_bad_post F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateTune) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI FRM PVR PVH PV8 SR SH S8 ZA ZAN ZF ZFN SC SS SST NOK STR.
  (*           (G08 speed, ENGINE-QED cut): the 11 status ranges, each its own part lemma *)
  assert (CS : (st < 57 \/ 113 < st) \/ (57 <= st <= 63) \/ (64 <= st <= 69) \/ (70 <= st <= 75) \/ (76 <= st <= 81) \/ (82 <= st <= 87) \/ (88 <= st <= 93) \/ (94 <= st <= 99) \/ (100 <= st <= 105) \/ (106 <= st <= 109) \/ (110 <= st <= 113)) by (clear - STR; lia).
  destruct CS as [C|[C|[C|[C|[C|[C|[C|[C|[C|[C|C]]]]]]]]]].
  - eapply deflateTune_bad_p0; eassumption.
  - eapply deflateTune_bad_p1; eassumption.
  - eapply deflateTune_bad_p2; eassumption.
  - eapply deflateTune_bad_p3; eassumption.
  - eapply deflateTune_bad_p4; eassumption.
  - eapply deflateTune_bad_p5; eassumption.
  - eapply deflateTune_bad_p6; eassumption.
  - eapply deflateTune_bad_p7; eassumption.
  - eapply deflateTune_bad_p8; eassumption.
  - eapply deflateTune_bad_p9; eassumption.
  - eapply deflateTune_bad_p10; eassumption.
Qed.

(* ===================================================================== *)
(** ** deflateSetHeader(strm, head) *)

(** the accepted return: Z_OK, s->gzhead = head *)
Definition dsh_post (F : bvmap 5 word) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (s hp : Z)
    (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0' t1' t2' a1 a2 a3 a4 a5 a6 a7 t3' t4' t5' t6' : word) (fc' : bv 32) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (ret_pc ra) fc' None m' (seg_rom psegs)
    /\ frm0 fc'
    /\ munch [(s + AddrP.o_deflate_state__gzhead, s + AddrP.o_deflate_state__gzhead + 8)] m m'
    /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ rw_cells psegs m' (s + AddrP.o_deflate_state__gzhead) [C8 (Z_to_bv 64 hp)].

(** on an accepted status: a gzip stream (wrap = 2) takes the header, any other wrapper refuses with Z_STREAM_ERROR
    and writes nothing *)
Lemma deflateSetHeader_raw : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv s st wr hp : Z) (za zf jh : word),
  mem_inv psegs m -> frm0 fc ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> dstatus_ok st ->
  ro_cells psegs m (s + AddrP.o_deflate_state__wrap) [C4 (Z_to_bv 64 wr)] -> -2^31 <= wr < 2^31 ->
  rw_cells psegs m (s + AddrP.o_deflate_state__gzhead) [C8 jh] ->
  evt psegs (fun ms' => (wr = 2 /\ dsh_post F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s hp m ms')
                        \/ (wr <> 2 /\ dpend_bad_post F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m ms'))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 hp) a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateSetHeader) fc None m (seg_rom psegs)).
Proof.
  intros until jh. intros MI FRM PVR PVH PV8 SR SH S8 ZA ZAN ZF ZFN SC SS SST SOK SW WRR HG.
  pose proof (munch_refl [(s + 56, s + 56 + 8)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  assert (STR : -2^31 <= st < 2^31) by (unfold dstatus_ok in SOK; cbn in SOK; lia).
  zstep. zstep. zstep. br_f B0. try clear B0.
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  zstep. zstep. br_f B4. try clear B4.
  zstep. zstep. br_t B6. try clear B6.
  zstep. rewrite (sx32_small st) by lia.
  (* + 0x54: lw wrap ; li a4,2 ; bne -> ret -2 ; li a0,0 ; sd head ; ret *)
  assert (TAIL : forall (a2' a4' a5' : word),
    evt psegs (fun ms' => (wr = 2 /\ dsh_post F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s hp m ms')
                          \/ (wr <> 2 /\ dpend_bad_post F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m ms'))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (-2)) (Z_to_bv 64 hp) a2' (Z_to_bv 64 s) a4' a5' a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrP.f_deflateSetHeader + 0x54))) fc None m (seg_rom psegs))).
  { intros a2' a4' a5'.
    zstep. rewrite (sx32_small wr) by lia. zstep. zstep.
    destruct (Z.eq_dec wr 2) as [W2|W2].
    - br_f B7. try clear B7. zstep. zstep. zstep.
      apply evt_done. left. split; [exact W2|]. unfold dsh_post. do 16 eexists. split; [unfold mkR; reflexivity|].
      repeat match goal with |- _ /\ _ => split end; try eassumption.
    - br_t B7. try clear B7. zstep.
      apply evt_done. right. split; [exact W2|]. unfold dpend_bad_post. do 15 eexists. split; [unfold mkR; reflexivity| exact FRM]. }
  unfold dstatus_ok in SOK. cbn [In] in SOK.
  destruct SOK as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; subst st.
  1: { zstep. zstep. zstep. br_t B7. try clear B7. zstep. zstep. br_f B8. try clear B8.
       zstep. zstep. br_f B9. try clear B9. zstep. apply TAIL. }
  7: { zstep. zstep. zstep. br_t B7. try clear B7. zstep. zstep. br_t B8. try clear B8. apply TAIL. }
  all: zstep; zstep; zstep; br_f B7; try clear B7;
       zstep; zstep; zstep; zstep; zstep; br_f B8; try clear B8; apply TAIL.
Qed.

(*           (G08 speed, ENGINE-QED cut of deflateSetHeader_bad): deflateSetHeader_bad restated with ONE more premise, the status range, LAST
   (11 parts covering every st; p1 .. p10 split only their own range of the jump table);
   deflateSetHeader_bad itself keeps its statement and is proved from them below *)
Lemma deflateSetHeader_bad_p0 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv s st : Z) (za zf : word),
  mem_inv psegs m -> frm0 fc ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  (st < 57 \/ 113 < st) ->
  evt psegs (dpend_bad_post F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateSetHeader) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI FRM PVR PVH PV8 SR SH S8 ZA ZAN ZF ZFN SC SS SST NOK STR RNG.
  (*           (G08 speed): small_bad_walk's steps as sentences (the same tactics; dst_in for cbn; tauto) *)
  zstep. zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bt.
  zstep. rewrite (sx32_small st) by lia.
  assert (N42 : st <> 42) by (intros ->; apply NOK; dst_in).
  assert (N666 : st <> 666) by (intros ->; apply NOK; dst_in).
  zstep. zstep. zstep.
  destruct (Z_le_dec 57 st) as [L57|L57]; [destruct (Z_le_dec st 113) as [H113|H113]|].
  1: exfalso; clear - L57 H113 RNG; lia.
  all: bt; zstep; zstep; bf; zstep; zstep; bt; zstep; apply evt_done; unfold dpend_bad_post; do 15 eexists; (split; [unfold mkR; reflexivity| exact FRM]).
Qed.

Lemma deflateSetHeader_bad_p1 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv s st : Z) (za zf : word),
  mem_inv psegs m -> frm0 fc ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  57 <= st <= 63 ->
  evt psegs (dpend_bad_post F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateSetHeader) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI FRM PVR PVH PV8 SR SH S8 ZA ZAN ZF ZFN SC SS SST NOK STR RNG.
  (*           (G08 speed): small_bad_walk's steps as sentences (the same tactics; dst_in for cbn; tauto) *)
  zstep. zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bt.
  zstep. rewrite (sx32_small st) by lia.
  assert (N42 : st <> 42) by (intros ->; apply NOK; dst_in).
  assert (N666 : st <> 666) by (intros ->; apply NOK; dst_in).
  zstep. zstep. zstep.
  destruct (Z_le_dec 57 st) as [L57|L57]; [destruct (Z_le_dec st 113) as [H113|H113]|].
  2: exfalso; clear - H113 RNG; lia.
  2: exfalso; clear - L57 RNG; lia.
  bf.
  assert (HIN : In st (map (fun k => 57 + Z.of_nat k) (seq 0 7)))
    by (apply in_map_iff; exists (Z.to_nat (st - 57)); split; [lia|]; apply in_seq; lia).
  vm_compute in HIN.
  repeat destruct HIN as [<-|HIN]; try contradiction; try (exfalso; apply NOK; dst_in).
  1-3: zstep; zstep; zstep; zstep; zstep; bt; zstep; zstep; bf; zstep; zstep; bt; zstep; apply evt_done; unfold dpend_bad_post; do 15 eexists; (split; [unfold mkR; reflexivity| exact FRM]).
  all: zstep; zstep; zstep; zstep; zstep; bt; zstep; zstep; bf; zstep; zstep; bt; zstep; apply evt_done; unfold dpend_bad_post; do 15 eexists; (split; [unfold mkR; reflexivity| exact FRM]).
Qed.

Lemma deflateSetHeader_bad_p2 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv s st : Z) (za zf : word),
  mem_inv psegs m -> frm0 fc ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  64 <= st <= 69 ->
  evt psegs (dpend_bad_post F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateSetHeader) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI FRM PVR PVH PV8 SR SH S8 ZA ZAN ZF ZFN SC SS SST NOK STR RNG.
  (*           (G08 speed): small_bad_walk's steps as sentences (the same tactics; dst_in for cbn; tauto) *)
  zstep. zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bt.
  zstep. rewrite (sx32_small st) by lia.
  assert (N42 : st <> 42) by (intros ->; apply NOK; dst_in).
  assert (N666 : st <> 666) by (intros ->; apply NOK; dst_in).
  zstep. zstep. zstep.
  destruct (Z_le_dec 57 st) as [L57|L57]; [destruct (Z_le_dec st 113) as [H113|H113]|].
  2: exfalso; clear - H113 RNG; lia.
  2: exfalso; clear - L57 RNG; lia.
  bf.
  assert (HIN : In st (map (fun k => 64 + Z.of_nat k) (seq 0 6)))
    by (apply in_map_iff; exists (Z.to_nat (st - 64)); split; [lia|]; apply in_seq; lia).
  vm_compute in HIN.
  repeat destruct HIN as [<-|HIN]; try contradiction; try (exfalso; apply NOK; dst_in).
  1-3: zstep; zstep; zstep; zstep; zstep; bt; zstep; zstep; bf; zstep; zstep; bt; zstep; apply evt_done; unfold dpend_bad_post; do 15 eexists; (split; [unfold mkR; reflexivity| exact FRM]).
  all: zstep; zstep; zstep; zstep; zstep; bt; zstep; zstep; bf; zstep; zstep; bt; zstep; apply evt_done; unfold dpend_bad_post; do 15 eexists; (split; [unfold mkR; reflexivity| exact FRM]).
Qed.

Lemma deflateSetHeader_bad_p3 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv s st : Z) (za zf : word),
  mem_inv psegs m -> frm0 fc ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  70 <= st <= 75 ->
  evt psegs (dpend_bad_post F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateSetHeader) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI FRM PVR PVH PV8 SR SH S8 ZA ZAN ZF ZFN SC SS SST NOK STR RNG.
  (*           (G08 speed): small_bad_walk's steps as sentences (the same tactics; dst_in for cbn; tauto) *)
  zstep. zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bt.
  zstep. rewrite (sx32_small st) by lia.
  assert (N42 : st <> 42) by (intros ->; apply NOK; dst_in).
  assert (N666 : st <> 666) by (intros ->; apply NOK; dst_in).
  zstep. zstep. zstep.
  destruct (Z_le_dec 57 st) as [L57|L57]; [destruct (Z_le_dec st 113) as [H113|H113]|].
  2: exfalso; clear - H113 RNG; lia.
  2: exfalso; clear - L57 RNG; lia.
  bf.
  assert (HIN : In st (map (fun k => 70 + Z.of_nat k) (seq 0 6)))
    by (apply in_map_iff; exists (Z.to_nat (st - 70)); split; [lia|]; apply in_seq; lia).
  vm_compute in HIN.
  repeat destruct HIN as [<-|HIN]; try contradiction; try (exfalso; apply NOK; dst_in).
  1-3: zstep; zstep; zstep; zstep; zstep; bt; zstep; zstep; bf; zstep; zstep; bt; zstep; apply evt_done; unfold dpend_bad_post; do 15 eexists; (split; [unfold mkR; reflexivity| exact FRM]).
  all: zstep; zstep; zstep; zstep; zstep; bt; zstep; zstep; bf; zstep; zstep; bt; zstep; apply evt_done; unfold dpend_bad_post; do 15 eexists; (split; [unfold mkR; reflexivity| exact FRM]).
Qed.

Lemma deflateSetHeader_bad_p4 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv s st : Z) (za zf : word),
  mem_inv psegs m -> frm0 fc ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  76 <= st <= 81 ->
  evt psegs (dpend_bad_post F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateSetHeader) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI FRM PVR PVH PV8 SR SH S8 ZA ZAN ZF ZFN SC SS SST NOK STR RNG.
  (*           (G08 speed): small_bad_walk's steps as sentences (the same tactics; dst_in for cbn; tauto) *)
  zstep. zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bt.
  zstep. rewrite (sx32_small st) by lia.
  assert (N42 : st <> 42) by (intros ->; apply NOK; dst_in).
  assert (N666 : st <> 666) by (intros ->; apply NOK; dst_in).
  zstep. zstep. zstep.
  destruct (Z_le_dec 57 st) as [L57|L57]; [destruct (Z_le_dec st 113) as [H113|H113]|].
  2: exfalso; clear - H113 RNG; lia.
  2: exfalso; clear - L57 RNG; lia.
  bf.
  assert (HIN : In st (map (fun k => 76 + Z.of_nat k) (seq 0 6)))
    by (apply in_map_iff; exists (Z.to_nat (st - 76)); split; [lia|]; apply in_seq; lia).
  vm_compute in HIN.
  repeat destruct HIN as [<-|HIN]; try contradiction; try (exfalso; apply NOK; dst_in).
  1-3: zstep; zstep; zstep; zstep; zstep; bt; zstep; zstep; bf; zstep; zstep; bt; zstep; apply evt_done; unfold dpend_bad_post; do 15 eexists; (split; [unfold mkR; reflexivity| exact FRM]).
  all: zstep; zstep; zstep; zstep; zstep; bt; zstep; zstep; bf; zstep; zstep; bt; zstep; apply evt_done; unfold dpend_bad_post; do 15 eexists; (split; [unfold mkR; reflexivity| exact FRM]).
Qed.

Lemma deflateSetHeader_bad_p5 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv s st : Z) (za zf : word),
  mem_inv psegs m -> frm0 fc ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  82 <= st <= 87 ->
  evt psegs (dpend_bad_post F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateSetHeader) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI FRM PVR PVH PV8 SR SH S8 ZA ZAN ZF ZFN SC SS SST NOK STR RNG.
  (*           (G08 speed): small_bad_walk's steps as sentences (the same tactics; dst_in for cbn; tauto) *)
  zstep. zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bt.
  zstep. rewrite (sx32_small st) by lia.
  assert (N42 : st <> 42) by (intros ->; apply NOK; dst_in).
  assert (N666 : st <> 666) by (intros ->; apply NOK; dst_in).
  zstep. zstep. zstep.
  destruct (Z_le_dec 57 st) as [L57|L57]; [destruct (Z_le_dec st 113) as [H113|H113]|].
  2: exfalso; clear - H113 RNG; lia.
  2: exfalso; clear - L57 RNG; lia.
  bf.
  assert (HIN : In st (map (fun k => 82 + Z.of_nat k) (seq 0 6)))
    by (apply in_map_iff; exists (Z.to_nat (st - 82)); split; [lia|]; apply in_seq; lia).
  vm_compute in HIN.
  repeat destruct HIN as [<-|HIN]; try contradiction; try (exfalso; apply NOK; dst_in).
  1-3: zstep; zstep; zstep; zstep; zstep; bt; zstep; zstep; bf; zstep; zstep; bt; zstep; apply evt_done; unfold dpend_bad_post; do 15 eexists; (split; [unfold mkR; reflexivity| exact FRM]).
  all: zstep; zstep; zstep; zstep; zstep; bt; zstep; zstep; bf; zstep; zstep; bt; zstep; apply evt_done; unfold dpend_bad_post; do 15 eexists; (split; [unfold mkR; reflexivity| exact FRM]).
Qed.

Lemma deflateSetHeader_bad_p6 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv s st : Z) (za zf : word),
  mem_inv psegs m -> frm0 fc ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  88 <= st <= 93 ->
  evt psegs (dpend_bad_post F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateSetHeader) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI FRM PVR PVH PV8 SR SH S8 ZA ZAN ZF ZFN SC SS SST NOK STR RNG.
  (*           (G08 speed): small_bad_walk's steps as sentences (the same tactics; dst_in for cbn; tauto) *)
  zstep. zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bt.
  zstep. rewrite (sx32_small st) by lia.
  assert (N42 : st <> 42) by (intros ->; apply NOK; dst_in).
  assert (N666 : st <> 666) by (intros ->; apply NOK; dst_in).
  zstep. zstep. zstep.
  destruct (Z_le_dec 57 st) as [L57|L57]; [destruct (Z_le_dec st 113) as [H113|H113]|].
  2: exfalso; clear - H113 RNG; lia.
  2: exfalso; clear - L57 RNG; lia.
  bf.
  assert (HIN : In st (map (fun k => 88 + Z.of_nat k) (seq 0 6)))
    by (apply in_map_iff; exists (Z.to_nat (st - 88)); split; [lia|]; apply in_seq; lia).
  vm_compute in HIN.
  repeat destruct HIN as [<-|HIN]; try contradiction; try (exfalso; apply NOK; dst_in).
  1-3: zstep; zstep; zstep; zstep; zstep; bt; zstep; zstep; bf; zstep; zstep; bt; zstep; apply evt_done; unfold dpend_bad_post; do 15 eexists; (split; [unfold mkR; reflexivity| exact FRM]).
  all: zstep; zstep; zstep; zstep; zstep; bt; zstep; zstep; bf; zstep; zstep; bt; zstep; apply evt_done; unfold dpend_bad_post; do 15 eexists; (split; [unfold mkR; reflexivity| exact FRM]).
Qed.

Lemma deflateSetHeader_bad_p7 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv s st : Z) (za zf : word),
  mem_inv psegs m -> frm0 fc ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  94 <= st <= 99 ->
  evt psegs (dpend_bad_post F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateSetHeader) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI FRM PVR PVH PV8 SR SH S8 ZA ZAN ZF ZFN SC SS SST NOK STR RNG.
  (*           (G08 speed): small_bad_walk's steps as sentences (the same tactics; dst_in for cbn; tauto) *)
  zstep. zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bt.
  zstep. rewrite (sx32_small st) by lia.
  assert (N42 : st <> 42) by (intros ->; apply NOK; dst_in).
  assert (N666 : st <> 666) by (intros ->; apply NOK; dst_in).
  zstep. zstep. zstep.
  destruct (Z_le_dec 57 st) as [L57|L57]; [destruct (Z_le_dec st 113) as [H113|H113]|].
  2: exfalso; clear - H113 RNG; lia.
  2: exfalso; clear - L57 RNG; lia.
  bf.
  assert (HIN : In st (map (fun k => 94 + Z.of_nat k) (seq 0 6)))
    by (apply in_map_iff; exists (Z.to_nat (st - 94)); split; [lia|]; apply in_seq; lia).
  vm_compute in HIN.
  repeat destruct HIN as [<-|HIN]; try contradiction; try (exfalso; apply NOK; dst_in).
  1-3: zstep; zstep; zstep; zstep; zstep; bt; zstep; zstep; bf; zstep; zstep; bt; zstep; apply evt_done; unfold dpend_bad_post; do 15 eexists; (split; [unfold mkR; reflexivity| exact FRM]).
  all: zstep; zstep; zstep; zstep; zstep; bt; zstep; zstep; bf; zstep; zstep; bt; zstep; apply evt_done; unfold dpend_bad_post; do 15 eexists; (split; [unfold mkR; reflexivity| exact FRM]).
Qed.

Lemma deflateSetHeader_bad_p8 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv s st : Z) (za zf : word),
  mem_inv psegs m -> frm0 fc ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  100 <= st <= 105 ->
  evt psegs (dpend_bad_post F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateSetHeader) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI FRM PVR PVH PV8 SR SH S8 ZA ZAN ZF ZFN SC SS SST NOK STR RNG.
  (*           (G08 speed): small_bad_walk's steps as sentences (the same tactics; dst_in for cbn; tauto) *)
  zstep. zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bt.
  zstep. rewrite (sx32_small st) by lia.
  assert (N42 : st <> 42) by (intros ->; apply NOK; dst_in).
  assert (N666 : st <> 666) by (intros ->; apply NOK; dst_in).
  zstep. zstep. zstep.
  destruct (Z_le_dec 57 st) as [L57|L57]; [destruct (Z_le_dec st 113) as [H113|H113]|].
  2: exfalso; clear - H113 RNG; lia.
  2: exfalso; clear - L57 RNG; lia.
  bf.
  assert (HIN : In st (map (fun k => 100 + Z.of_nat k) (seq 0 6)))
    by (apply in_map_iff; exists (Z.to_nat (st - 100)); split; [lia|]; apply in_seq; lia).
  vm_compute in HIN.
  repeat destruct HIN as [<-|HIN]; try contradiction; try (exfalso; apply NOK; dst_in).
  1-3: zstep; zstep; zstep; zstep; zstep; bt; zstep; zstep; bf; zstep; zstep; bt; zstep; apply evt_done; unfold dpend_bad_post; do 15 eexists; (split; [unfold mkR; reflexivity| exact FRM]).
  all: zstep; zstep; zstep; zstep; zstep; bt; zstep; zstep; bf; zstep; zstep; bt; zstep; apply evt_done; unfold dpend_bad_post; do 15 eexists; (split; [unfold mkR; reflexivity| exact FRM]).
Qed.

Lemma deflateSetHeader_bad_p9 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv s st : Z) (za zf : word),
  mem_inv psegs m -> frm0 fc ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  106 <= st <= 109 ->
  evt psegs (dpend_bad_post F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateSetHeader) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI FRM PVR PVH PV8 SR SH S8 ZA ZAN ZF ZFN SC SS SST NOK STR RNG.
  (*           (G08 speed): small_bad_walk's steps as sentences (the same tactics; dst_in for cbn; tauto) *)
  zstep. zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bt.
  zstep. rewrite (sx32_small st) by lia.
  assert (N42 : st <> 42) by (intros ->; apply NOK; dst_in).
  assert (N666 : st <> 666) by (intros ->; apply NOK; dst_in).
  zstep. zstep. zstep.
  destruct (Z_le_dec 57 st) as [L57|L57]; [destruct (Z_le_dec st 113) as [H113|H113]|].
  2: exfalso; clear - H113 RNG; lia.
  2: exfalso; clear - L57 RNG; lia.
  bf.
  assert (HIN : In st (map (fun k => 106 + Z.of_nat k) (seq 0 4)))
    by (apply in_map_iff; exists (Z.to_nat (st - 106)); split; [lia|]; apply in_seq; lia).
  vm_compute in HIN.
  repeat destruct HIN as [<-|HIN]; try contradiction; try (exfalso; apply NOK; dst_in).
  1-3: zstep; zstep; zstep; zstep; zstep; bt; zstep; zstep; bf; zstep; zstep; bt; zstep; apply evt_done; unfold dpend_bad_post; do 15 eexists; (split; [unfold mkR; reflexivity| exact FRM]).
  all: zstep; zstep; zstep; zstep; zstep; bt; zstep; zstep; bf; zstep; zstep; bt; zstep; apply evt_done; unfold dpend_bad_post; do 15 eexists; (split; [unfold mkR; reflexivity| exact FRM]).
Qed.

Lemma deflateSetHeader_bad_p10 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv s st : Z) (za zf : word),
  mem_inv psegs m -> frm0 fc ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  110 <= st <= 113 ->
  evt psegs (dpend_bad_post F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateSetHeader) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI FRM PVR PVH PV8 SR SH S8 ZA ZAN ZF ZFN SC SS SST NOK STR RNG.
  (*           (G08 speed): small_bad_walk's steps as sentences (the same tactics; dst_in for cbn; tauto) *)
  zstep. zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bf.
  zstep. zstep. bt.
  zstep. rewrite (sx32_small st) by lia.
  assert (N42 : st <> 42) by (intros ->; apply NOK; dst_in).
  assert (N666 : st <> 666) by (intros ->; apply NOK; dst_in).
  zstep. zstep. zstep.
  destruct (Z_le_dec 57 st) as [L57|L57]; [destruct (Z_le_dec st 113) as [H113|H113]|].
  2: exfalso; clear - H113 RNG; lia.
  2: exfalso; clear - L57 RNG; lia.
  bf.
  assert (HIN : In st (map (fun k => 110 + Z.of_nat k) (seq 0 4)))
    by (apply in_map_iff; exists (Z.to_nat (st - 110)); split; [lia|]; apply in_seq; lia).
  vm_compute in HIN.
  repeat destruct HIN as [<-|HIN]; try contradiction; try (exfalso; apply NOK; dst_in).
  all: zstep; zstep; zstep; zstep; zstep; bt; zstep; zstep; bf; zstep; zstep; bt; zstep; apply evt_done; unfold dpend_bad_post; do 15 eexists; (split; [unfold mkR; reflexivity| exact FRM]).
Qed.

Lemma deflateSetHeader_bad : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv s st : Z) (za zf : word),
  mem_inv psegs m -> frm0 fc ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  evt psegs (dpend_bad_post F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateSetHeader) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI FRM PVR PVH PV8 SR SH S8 ZA ZAN ZF ZFN SC SS SST NOK STR.
  (*           (G08 speed, ENGINE-QED cut): the 11 status ranges, each its own part lemma *)
  assert (CS : (st < 57 \/ 113 < st) \/ (57 <= st <= 63) \/ (64 <= st <= 69) \/ (70 <= st <= 75) \/ (76 <= st <= 81) \/ (82 <= st <= 87) \/ (88 <= st <= 93) \/ (94 <= st <= 99) \/ (100 <= st <= 105) \/ (106 <= st <= 109) \/ (110 <= st <= 113)) by (clear - STR; lia).
  destruct CS as [C|[C|[C|[C|[C|[C|[C|[C|[C|[C|C]]]]]]]]]].
  - eapply deflateSetHeader_bad_p0; eassumption.
  - eapply deflateSetHeader_bad_p1; eassumption.
  - eapply deflateSetHeader_bad_p2; eassumption.
  - eapply deflateSetHeader_bad_p3; eassumption.
  - eapply deflateSetHeader_bad_p4; eassumption.
  - eapply deflateSetHeader_bad_p5; eassumption.
  - eapply deflateSetHeader_bad_p6; eassumption.
  - eapply deflateSetHeader_bad_p7; eassumption.
  - eapply deflateSetHeader_bad_p8; eassumption.
  - eapply deflateSetHeader_bad_p9; eassumption.
  - eapply deflateSetHeader_bad_p10; eassumption.
Qed.
