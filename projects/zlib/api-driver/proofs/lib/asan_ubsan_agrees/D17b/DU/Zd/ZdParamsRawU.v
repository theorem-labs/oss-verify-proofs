(*         (Part D, unit E, E7.5,           ): raw walks of deflateParams on the UBSan image, in ZdReset2RawU's style
   (memory cells only, struct fields as AddrU.o_<struct>__<field>). deflateParams has a 64-byte frame (ra, s0 .. s5),
   may call deflate(strm, Z_BLOCK) (left to the caller: ZdParamsU's Section hypothesis ZD_BLOCK), and on a level switch
   from 0 with matches calls slide_hash or clears the hash with memset (F_memset). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.   (* the build's address table: qualified names only, never Import *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (* addr! : compound table addresses *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require F_memset.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateLz DeflateParams.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdRawU ZdSmallRawU ZdResetRawU ZdReset2RawU ZdCellsU ZdFrameU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** the entry: the frame, the state checks *)

(** on an accepted status, the walk reaches + 0xa4 (li a3,-1) with the frame stored and nothing else written *)
Lemma dp_entry : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv s st : Z) (za zf : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 64 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegs m (pv + AddrU.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrU.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrU.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrU.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrU.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> dstatus_ok st ->
  (forall (m0 : mem) (j : list byte) (a3' a4' a5' : word),
     mem_inv psegs m0 -> stk psegs m0 lo (bv_unsigned sp + -64) ->
     rw_cells psegs m0 (bv_unsigned sp + -64) [CB 8 j; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
     munch [(bv_unsigned sp + -64, bv_unsigned sp)] m m0 -> wmono psegs m m0 ->
     evt psegs Q
       (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 pv) (Z_to_bv 64 (-2)) a1 a2
                a3' a4' a5' a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0xa4))) fc None m0 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrU.f_deflateParams) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST SOK K.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -64, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  assert (STR : -2^31 <= st < 2^31) by (unfold dstatus_ok in SOK; cbn in SOK; lia).
  carve_frame 64%nat ST.
  (* addi sp ; seven sd ; mv s1,a0 ; li a0,-2 *)
  do 10 zstep.
  (* beqz strm ; andi ; bnez (trap) ; ld zalloc ; beqz ; ld zfree ; beqz ; ld state ; beqz ; andi ; bnez ; ld strm ; beq *)
  zstep. br_f B0. try clear B0.
  zstep. zstep. br_f_by B1 ltac:(apply B1; apply land7_mod8; lia). try clear B1.
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  zstep. zstep. br_f B4. try clear B4.
  zstep. zstep. br_f_by B5 ltac:(apply B5; apply land7_mod8; lia). try clear B5.
  zstep. zstep. br_t B6. try clear B6.
  (* + 0x80: lw status *)
  zstep. rewrite (sx32_small st) by lia.
  match goal with |- evt _ _ (MS _ _ _ _ _ ?M0 _) =>
    assert (TAIL : forall a3' a4' a5' : word,
      evt psegs Q
        (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 pv) (Z_to_bv 64 (-2)) a1 a2
                 a3' a4' a5' a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0xa4))) fc None M0 (seg_rom psegs)))
      by (intros a3' a4' a5'; eapply K; eassumption)
  end.
  unfold dstatus_ok in SOK. cbn [In] in SOK.
  destruct SOK as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; subst st.
  (* INIT 42: out of the bitmask's range, then li 42 ; beq *)
  1: { zstep. zstep. zstep. br_t B7. try clear B7. zstep. zstep. br_t B8. try clear B8. apply TAIL. }
  (* FINISH 666: out of range, not 42, li 666 ; bne (not taken) ; j *)
  7: { zstep. zstep. zstep. br_t B7. try clear B7. zstep. zstep. br_f B8. try clear B8.
       zstep. zstep. br_f B9. try clear B9. zstep. apply TAIL. }
  (* GZIP 57 .. BUSY 113: the rodata bitmask has the bit set *)
  all: zstep; zstep; zstep; br_f B7; try clear B7;
       zstep; zstep; zstep; zstep; zstep; br_f B8; try clear B8; apply TAIL.
Qed.

(** the epilogue at + 0x5c: the six callee-saved registers and ra back from the frame, a0 returned *)
Lemma dp_ret : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
     ra' s0' s1' s2' s3' s4' s5' : word) (lo : Z) (j : list byte),
  stk psegs m lo (bv_unsigned sp + -64) -> lo + 64 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -64) [CB 8 j; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  evt psegs (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                 F (ret_pc ra) fc None m (seg_rom psegs) /\ stk psegs m lo (bv_unsigned sp))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5'
             s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x5c))) fc None m (seg_rom psegs)).
Proof.
  intros until j. intros ST LOSP FR. pose proof (proj1 ST) as LO0.
  do 9 zstep.
  apply evt_done. split; [reflexivity|].
  release_frame FR ST (bv_unsigned sp). exact ST.
Qed.

(* ===================================================================== *)
(** ** configuration_table: the row of a level, as the walk reads it *)

(** the block function a row names (deflate.c: stored for level 0, fast for 1 .. 3, slow for 4 .. 9) *)
Definition cfg_fptr (l : Z) : Z :=
  if l =? 0 then AddrU.f_deflate_stored else if l <=? 3 then AddrU.f_deflate_fast else AddrU.f_deflate_slow.

Lemma cfg_fptr_range : forall l, 0 < cfg_fptr l < 2^63.
Proof. intros l. unfold cfg_fptr. destruct (l =? 0); [|destruct (l <=? 3)]; lia. Qed.

(** two rows name the same block function iff the levels are in the same class (DeflateParams.cfg_func) *)
Lemma cfg_fptr_eq : forall l1 l2, cfg_fptr l1 = cfg_fptr l2 <-> DeflateParams.cfg_func l1 = DeflateParams.cfg_func l2.
Proof.
  intros l1 l2. unfold cfg_fptr, DeflateParams.cfg_func.
  destruct (l1 =? 0), (l2 =? 0); [| | |destruct (l1 <=? 3), (l2 <=? 3)]; try destruct (l1 <=? 3); try destruct (l2 <=? 3);
    split; intros H; first [reflexivity | discriminate H | lia].
Qed.

Lemma bytes_at_slice_p : forall m a bs off k,
  bytes_at psegs m a bs -> (off + k <= length bs)%nat ->
  bytes_at psegs m (a + Z.of_nat off) (firstn k (skipn off bs)).
Proof.
  intros m a bs off k H Hk.
  rewrite <- (firstn_skipn off bs) in H. apply bytes_at_app in H. destruct H as [_ H].
  rewrite length_firstn in H. replace (Nat.min off (length bs)) with off in H by lia.
  rewrite <- (firstn_skipn k (skipn off bs)) in H. apply bytes_at_app in H. destruct H as [H _]. exact H.
Qed.

(** byte lists equal by their values (the image's bytes and Z_to_bv's carry different well-formedness proofs) *)
Lemma bytes_eq_unsigned : forall l1 l2 : list byte, map (@bv_unsigned 8) l1 = map (@bv_unsigned 8) l2 -> l1 = l2.
Proof.
  induction l1 as [|a l1 IH]; intros [|b l2] H; cbn in H; try discriminate; [reflexivity|].
  injection H as Hab Hl. f_equal; [apply bv_eq; exact Hab | apply IH; exact Hl].
Qed.

(** the walker's form of an unsigned compare of a non-negative int (land_neg64, ZdResetRawU, for a negative one) *)
Lemma land_pos64 : forall w, 0 <= w < 2^64 -> Z.land w 18446744073709551615 = w.
Proof. intros w Hw. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.

(** refute a zified unsigned compare of an int argument, whatever form the walker left it in *)
Local Ltac uland K :=
  first [ lia | rewrite land_pos64 in K by lia; lia | rewrite land_neg64 in K by lia; lia
        | match type of K with context [Z.land ?w 18446744073709551615] =>
            destruct (Z_lt_le_dec w 0); [rewrite land_neg64 in K by lia | rewrite land_pos64 in K by lia]; lia end ].
Local Ltac ubt K := br_t_by K ltac:(uland K).
Local Ltac ubf K := br_f_by K ltac:(uland K).

Lemma zx32_smallP : forall v, 0 <= v < 2^32 -> zx32 (Z_to_bv 64 v) = Z_to_bv 64 v.
Proof. intros v Hv. unfold zx32. rewrite (unsigned_lit v) by lia. rewrite Z.mod_small by lia. reflexivity. Qed.

Lemma zx16_smallP : forall v, 0 <= v < 2^16 -> zx16 (Z_to_bv 64 v) = Z_to_bv 64 v.
Proof. intros v Hv. unfold zx16. rewrite (unsigned_lit v) by lia. rewrite Z.mod_small by lia. reflexivity. Qed.

(** the signed compares of UBSan's long overflow checks (`sgtz` / `slt` / `slti`), on literals in range *)
Lemma lts_litP : forall a b, -2^63 <= a < 2^63 -> -2^63 <= b < 2^63 -> bv_lts (Z_to_bv 64 a) (Z_to_bv 64 b) = (a <? b).
Proof.
  intros a b Ha Hb. unfold bv_lts. rewrite !zb_signed, !unsigned_lit_wrap.
  destruct (Z.ltb_spec (a mod 2^64) (2^63)); destruct (Z.ltb_spec (b mod 2^64) (2^63));
  apply eq_true_iff_eq; rewrite !Z.ltb_lt; Z.div_mod_to_equations; lia.
Qed.

Lemma v_slt_lit : forall a b, -2^63 <= a < 2^63 -> -2^63 <= b < 2^63 ->
  v_slt (Z_to_bv 64 a) (Z_to_bv 64 b) = if a <? b then Z_to_bv 64 1 else Z_to_bv 64 0.
Proof. intros a b Ha Hb. unfold v_slt, c_lts. rewrite lts_litP by lia. reflexivity. Qed.

Lemma z2bv_eqm : forall a b, (exists q, a = b + q * 2^64) -> Z_to_bv 64 a = Z_to_bv 64 b.
Proof.
  intros a b [q ->]. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with (2^64). rewrite Z.mod_add by lia. reflexivity.
Qed.

(** `ss - bs` (strstart a uInt, block_start a long): the trap `(bs > 0) != (ss - bs < ss)` is not taken *)
Lemma sub_trap_ok : forall ss bs, -2^63 <= bs < 2^63 -> 0 <= ss < 2^32 -> ss - bs < 2^63 ->
  bv_eqb (v_slt (Z_to_bv 64 0) (Z_to_bv 64 bs)) (v_slt (Z_to_bv 64 (ss + - bv_unsigned (Z_to_bv 64 bs))) (Z_to_bv 64 ss)) = true.
Proof.
  intros ss bs Hb Hs Hd.
  replace (Z_to_bv 64 (ss + - bv_unsigned (Z_to_bv 64 bs))) with (Z_to_bv 64 (ss - bs)).
  2: { rewrite unsigned_lit_wrap. apply z2bv_eqm. exists (- (bs / 2^64)). pose proof (Z.div_mod bs (2^64) ltac:(lia)). lia. }
  rewrite !v_slt_lit by lia.
  destruct (Z.ltb_spec 0 bs), (Z.ltb_spec (ss - bs) ss); first [ exfalso; lia | apply bv_eqb_refl ].
Qed.

Lemma sub_bs_eq : forall ss bs, Z_to_bv 64 (ss + - bv_unsigned (Z_to_bv 64 bs)) = Z_to_bv 64 (ss - bs).
Proof.
  intros ss bs. rewrite unsigned_lit_wrap. apply z2bv_eqm. exists (bs / 2^64).
  pose proof (Z.div_mod bs (2^64) ltac:(lia)). lia.
Qed.

Lemma sub_bs_la_eq : forall ss bs la, Z_to_bv 64 (ss + - bv_unsigned (Z_to_bv 64 bs) + la) = Z_to_bv 64 (ss - bs + la).
Proof.
  intros ss bs la. rewrite unsigned_lit_wrap. apply z2bv_eqm. exists (bs / 2^64).
  pose proof (Z.div_mod bs (2^64) ltac:(lia)). lia.
Qed.

(** `(ss - bs) + la` (lookahead a uInt): the trap `(la < 0) != (sum < ss - bs)` is not taken *)
Lemma add_trap_ok : forall ss bs la, -2^63 <= bs < 2^63 -> 0 <= ss < 2^32 -> 0 <= la < 2^32 -> ss - bs + la < 2^63 ->
  bv_eqb (v_slti (Z_to_bv 64 la) 0) (v_slt (Z_to_bv 64 (ss - bs + la)) (Z_to_bv 64 (ss - bs))) = true.
Proof.
  intros ss bs la Hb Hs Hl Hd. rewrite v_slt_lit by lia.
  unfold v_slti, zsig. rewrite zb_signed, unsigned_lit by lia.
  destruct (Z.ltb_spec la (2^63)); [|lia]. destruct (Z.ltb_spec la 0); [lia|].
  destruct (Z.ltb_spec (ss - bs + la) (ss - bs)); [lia|]. apply bv_eqb_refl.
Qed.

Lemma ten_cases : forall l, 0 <= l <= 9 ->
  l = 0 \/ l = 1 \/ l = 2 \/ l = 3 \/ l = 4 \/ l = 5 \/ l = 6 \/ l = 7 \/ l = 8 \/ l = 9.
Proof. intros l H. lia. Qed.

(** the row's function pointer, at the address the walk computes ([table + level * 16 + 8]) *)
Lemma cfg_fptr_cell : forall (m : mem) l, ro_cells psegs m AddrU.d_configuration_table [CB 160 cfg_tab_bytes] -> 0 <= l <= 9 ->
  ro_cells psegs m (AddrU.d_configuration_table + l * 16 + 8) [C8 (Z_to_bv 64 (cfg_fptr l))].
Proof.
  intros m l (_ & BA) Hl. cbn [cells_bytes cbytes] in BA. rewrite app_nil_r in BA.
  let v := eval vm_compute in cfg_tab_bytes in change cfg_tab_bytes with v in BA.
  split; [cbn; tauto|]. cbn [cells_bytes cbytes]. rewrite app_nil_r.
  replace (AddrU.d_configuration_table + l * 16 + 8) with (AddrU.d_configuration_table + Z.of_nat (Z.to_nat (l * 16 + 8)))
    by lia.
  match type of BA with bytes_at _ _ _ ?v =>
    replace (le8 (Z_to_bv 64 (cfg_fptr l))) with (firstn 8 (skipn (Z.to_nat (l * 16 + 8)) v)) end.
  - apply bytes_at_slice_p; [exact BA|]. cbn [length]. lia.
  - destruct (ten_cases l Hl) as [->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]]; apply bytes_eq_unsigned; vm_compute; reflexivity.
Qed.

(** the row's four u16 (good, lazy, nice, chain), at [table + level * 16] *)
Lemma cfg_row_cell : forall (m : mem) l, ro_cells psegs m AddrU.d_configuration_table [CB 160 cfg_tab_bytes] -> 0 <= l <= 9 ->
  ro_cells psegs m (AddrU.d_configuration_table + l * 16)
    [C2 (Z_to_bv 64 (cfg_good l)); C2 (Z_to_bv 64 (cfg_lazy l)); C2 (Z_to_bv 64 (cfg_nice l)); C2 (Z_to_bv 64 (cfg_chain l))].
Proof.
  intros m l (_ & BA) Hl. cbn [cells_bytes cbytes] in BA. rewrite app_nil_r in BA.
  let v := eval vm_compute in cfg_tab_bytes in change cfg_tab_bytes with v in BA.
  split; [cbn; tauto|]. cbn [cells_bytes cbytes].
  replace (AddrU.d_configuration_table + l * 16) with (AddrU.d_configuration_table + Z.of_nat (Z.to_nat (l * 16))) by lia.
  match type of BA with bytes_at _ _ _ ?v =>
    replace (le2 (Z_to_bv 64 (cfg_good l)) ++ le2 (Z_to_bv 64 (cfg_lazy l)) ++ le2 (Z_to_bv 64 (cfg_nice l))
             ++ le2 (Z_to_bv 64 (cfg_chain l)) ++ []) with (firstn 8 (skipn (Z.to_nat (l * 16)) v)) end.
  - apply bytes_at_slice_p; [exact BA|]. cbn [length]. lia.
  - destruct (ten_cases l Hl) as [->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]]; apply bytes_eq_unsigned; vm_compute; reflexivity.
Qed.

(** the row's fields are u16 *)
Lemma cfg_row_range : forall l, 0 <= l <= 9 ->
  0 <= cfg_good l < 2^16 /\ 0 <= cfg_lazy l < 2^16 /\ 0 <= cfg_nice l < 2^16 /\ 0 <= cfg_chain l < 2^16.
Proof.
  intros l Hl. destruct (ten_cases l Hl) as [->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]];
    vm_compute; repeat split; discriminate.
Qed.

(* ===================================================================== *)
(** ** + 0xa4: the arguments, the function classes, the flush test *)

(** [nl] is the level after Z_DEFAULT_COMPRESSION -> 6; [lv0] / [st0] / [lf0] the state's level, strategy, last_flush.
    Three exits: bad arguments (+ 0x5c, a0 = Z_STREAM_ERROR), the flush (deflate(strm, Z_BLOCK) called, ra = + 0x170,
    s4 / s5 = level / strategy), no flush (+ 0x110, a0 = the old level). Nothing is written. *)
Lemma dp_args : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (s pv level strategy nl lv0 st0 lf0 : Z),
  0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  -2^31 <= level < 2^31 -> -2^31 <= strategy < 2^31 -> nl = (if level =? -1 then 6 else level) ->
  ro_cells psegs m (s + AddrU.o_deflate_state__level) [C4 (Z_to_bv 64 lv0)] -> 0 <= lv0 <= 9 ->
  ro_cells psegs m (s + AddrU.o_deflate_state__strategy) [C4 (Z_to_bv 64 st0)] -> -2^31 <= st0 < 2^31 ->
  ro_cells psegs m (s + AddrU.o_deflate_state__last_flush) [C4 (Z_to_bv 64 lf0)] -> -2^31 <= lf0 < 2^31 ->
  ro_cells psegs m AddrU.d_configuration_table [CB 160 cfg_tab_bytes] ->
  ((nl < 0 \/ 9 < nl \/ strategy < 0 \/ 4 < strategy) ->
   forall a1' a3' a4' a5' : word,
     evt psegs Q
       (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 pv) (Z_to_bv 64 (-2)) a1' (Z_to_bv 64 strategy)
                a3' a4' a5' a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x5c))) fc None m (seg_rom psegs))) ->
  (0 <= nl <= 9 -> 0 <= strategy <= 4 ->
   (strategy <> st0 \/ DeflateParams.cfg_func lv0 <> DeflateParams.cfg_func nl) -> lf0 <> -2 ->
   forall a3' a4' a5' : word,
     evt psegs Q
       (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x170))) sp gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 pv)
                (Z_to_bv 64 pv) (Z_to_bv 64 5) (Z_to_bv 64 strategy) a3' a4' a5' a6 a7
                (Z_to_bv 64 AddrU.d_configuration_table) (Z_to_bv 64 (2^64 - 1 - AddrU.d_configuration_table))
                (Z_to_bv 64 nl) (Z_to_bv 64 strategy) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrU.f_deflate) fc None m (seg_rom psegs))) ->
  (0 <= nl <= 9 -> 0 <= strategy <= 4 ->
   ((strategy = st0 /\ DeflateParams.cfg_func lv0 = DeflateParams.cfg_func nl) \/ lf0 = -2) ->
   forall a3' a4' a5' : word,
     evt psegs Q
       (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 pv) (Z_to_bv 64 lv0) (Z_to_bv 64 nl) (Z_to_bv 64 strategy)
                a3' a4' a5' a6 a7 (Z_to_bv 64 AddrU.d_configuration_table)
                (Z_to_bv 64 (2^64 - 1 - AddrU.d_configuration_table)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x110))) fc None m (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 pv) (Z_to_bv 64 (-2)) (Z_to_bv 64 level) (Z_to_bv 64 strategy)
             a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0xa4))) fc None m (seg_rom psegs)).
Proof.
  intros until lf0. intros SR SH S8 LR STR Enl CLV LVR CST STR0 CLF LFR CTAB KBAD KCALL KSW.
  (* + 0xb0 on, with the level normalised *)
  assert (REST : -2^31 <= nl < 2^31 ->
    evt psegs Q
      (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 pv) (Z_to_bv 64 (-2)) (Z_to_bv 64 nl) (Z_to_bv 64 strategy)
               (Z_to_bv 64 (-1)) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0xb0))) fc None m (seg_rom psegs))).
  { intros NLR.
    (* li a3,4 ; bltu (strategy) *)
    zstep. zstep.
    destruct (Z_lt_le_dec 4 strategy) as [S4|S4]; [|destruct (Z_lt_le_dec strategy 0) as [S0|S0]].
    { br_t_by B0 ltac:(uland B0). try clear B0. apply KBAD. lia. }
    { br_t_by B0 ltac:(uland B0). try clear B0. apply KBAD. lia. }
    br_f_by B0 ltac:(uland B0). try clear B0.
    (* li a3,9 ; bltu (level) *)
    zstep. zstep.
    destruct (Z_lt_le_dec 9 nl) as [L9|L9]; [|destruct (Z_lt_le_dec nl 0) as [L0|L0]].
    { br_t_by B1 ltac:(uland B1). try clear B1. apply KBAD. lia. }
    { br_t_by B1 ltac:(uland B1). try clear B1. apply KBAD. lia. }
    br_f_by B1 ltac:(uland B1). try clear B1.
    (* lw level ; li 10 ; bgeu (the table index guard) ; slli ; auipc ; addi ; not ; bltu (the pointer guard) *)
    zstep. rewrite (sx32_small lv0) by lia. zstep. zstep. ubf B2. try clear B2.
    zstep. zstep. zstep. zstep. rewrite Z.shiftl_mul_pow2 in * by lia.
    zstep. ubf B3. try clear B3.
    (* lw strategy ; bne *)
    zstep. rewrite (sx32_small st0) by lia. zstep.
    assert (T104 : (strategy <> st0 \/ DeflateParams.cfg_func lv0 <> DeflateParams.cfg_func nl) -> forall a3' a4' : word,
      evt psegs Q
        (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 pv) (Z_to_bv 64 lv0) (Z_to_bv 64 nl) (Z_to_bv 64 strategy)
                 a3' a4' a5 a6 a7 (Z_to_bv 64 AddrU.d_configuration_table)
                 (Z_to_bv 64 (2^64 - 1 - AddrU.d_configuration_table)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x104))) fc None m (seg_rom psegs))).
    { intros DIF a3' a4'.
      (* lw last_flush ; li -2 ; bne *)
      zstep. rewrite (sx32_small lf0) by lia. zstep. zstep.
      destruct (Z.eq_dec lf0 (-2)) as [E2|N2].
      - ubf B4. try clear B4. apply KSW; [lia | lia | right; exact E2].
      - ubt B4. try clear B4.
        (* mv s4,a1 ; li a1,5 ; mv a0,s1 ; mv s5,a2 ; jal deflate *)
        do 5 zstep. apply KCALL; [lia | lia | exact DIF | exact N2]. }
    destruct (Z.eq_dec strategy st0) as [ES|NS].
    2: { ubt B4. try clear B4. apply T104. left; exact NS. }
    ubf B4. try clear B4.
    (* slli ; bltu (the pointer guard) ; two adds ; the two rows' function pointers ; beq *)
    pose proof (cfg_fptr_cell m lv0 CTAB LVR) as CF0. pose proof (cfg_fptr_cell m nl CTAB ltac:(lia)) as CF1.
    pose proof (cfg_fptr_range lv0) as FR0. pose proof (cfg_fptr_range nl) as FR1.
    zstep. rewrite Z.shiftl_mul_pow2 in * by lia. zstep. ubf B5. try clear B5.
    zstep. zstep. zstep. zstep. zstep.
    destruct (Z.eq_dec (DeflateParams.cfg_func lv0) (DeflateParams.cfg_func nl)) as [EF|NF].
    - pose proof (proj2 (cfg_fptr_eq lv0 nl) EF) as EP. rewrite EP in *.
      ubt B6. try clear B6. apply KSW; [lia | lia | left; split; [exact ES | exact EF]].
    - assert (NP : cfg_fptr lv0 <> cfg_fptr nl) by (intros E; apply NF; apply (proj1 (cfg_fptr_eq lv0 nl) E)).
      ubf B6. try clear B6. apply T104. right; exact NF. }
  destruct (Z.eq_dec level (-1)) as [EL|NL].
  - subst level. cbn in Enl. subst nl.
    zstep. zstep. ubf B0. try clear B0. zstep. apply REST. lia.
  - rewrite (proj2 (Z.eqb_neq _ _) NL) in Enl. subst nl.
    zstep. zstep. ubt B0. try clear B0. apply REST. lia.
Qed.

(* ===================================================================== *)
(** ** + 0x170: back from deflate(strm, Z_BLOCK) *)

(** [rc] is deflate's return; [ai] the stream's avail_in, [bs] / [ss] / [la] / [lv1] the new state's block_start,
    strstart, lookahead, level. The UBSan checks of `(s->strstart - s->block_start) + s->lookahead` (long arithmetic)
    need [ss - bs + la < 2^63]. Exits: rc = Z_STREAM_ERROR or Z_BUF_ERROR (+ 0x5c), else the level switch at + 0x114
    (lv1 <> level) or + 0x254 (lv1 = level). Nothing is written. *)
Lemma dp_post : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (s pv nl strategy rc ai bs ss la lv1 : Z),
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  -2^31 <= rc < 2^31 -> 0 <= nl <= 9 -> -2^31 <= strategy < 2^31 ->
  ro_cells psegs m (pv + AddrU.o_z_stream__avail_in) [C4 (Z_to_bv 64 ai)] -> 0 <= ai < 2^31 ->
  ro_cells psegs m (s + AddrU.o_deflate_state__block_start) [C8 (Z_to_bv 64 bs)] -> -2^63 <= bs < 2^63 ->
  ro_cells psegs m (s + AddrU.o_deflate_state__strstart) [C4 (Z_to_bv 64 ss)] -> 0 <= ss < 2^32 ->
  ro_cells psegs m (s + AddrU.o_deflate_state__lookahead) [C4 (Z_to_bv 64 la)] -> 0 <= la < 2^32 ->
  bs <= ss -> ss - bs + la < 2^63 ->
  ro_cells psegs m (s + AddrU.o_deflate_state__level) [C4 (Z_to_bv 64 lv1)] -> 0 <= lv1 <= 9 ->
  (rc = -2 -> forall a3' : word,
     evt psegs Q
       (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 pv) (Z_to_bv 64 (-2)) a1 a2 a3' a4 a5 a6 a7
                s2 s3 (Z_to_bv 64 nl) (Z_to_bv 64 strategy) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x5c))) fc None m (seg_rom psegs))) ->
  (rc <> -2 -> (ai <> 0 \/ ss - bs + la <> 0) -> forall a3' a4' a5' : word,
     evt psegs Q
       (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 pv) (Z_to_bv 64 (-5)) a1 a2 a3' a4' a5' a6 a7
                s2 s3 (Z_to_bv 64 nl) (Z_to_bv 64 strategy) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x5c))) fc None m (seg_rom psegs))) ->
  (rc <> -2 -> ai = 0 -> ss - bs + la = 0 -> lv1 <> nl -> forall a3' a4' a5' : word,
     evt psegs Q
       (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 pv) (Z_to_bv 64 lv1) (Z_to_bv 64 nl) (Z_to_bv 64 strategy)
                a3' a4' a5' a6 a7 s2 s3 (Z_to_bv 64 nl) (Z_to_bv 64 strategy) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x114))) fc None m (seg_rom psegs))) ->
  (rc <> -2 -> ai = 0 -> ss - bs + la = 0 -> lv1 = nl -> forall a3' a4' a5' : word,
     evt psegs Q
       (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 pv) (Z_to_bv 64 lv1) (Z_to_bv 64 nl) (Z_to_bv 64 strategy)
                a3' a4' a5' a6 a7 s2 s3 (Z_to_bv 64 nl) (Z_to_bv 64 strategy) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x258))) fc None m (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 pv) (Z_to_bv 64 rc) a1 a2 a3 a4 a5 a6 a7
             s2 s3 (Z_to_bv 64 nl) (Z_to_bv 64 strategy) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x170))) fc None m (seg_rom psegs)).
Proof.
  intros until lv1. intros PVR PVH PV8 SR SH S8 RCR NLR STR CAI AIR CBS BSR CSS SSR CLA LAR BSS SUM CLV LVR K2 K5 KSW KSAME.
  (* mv a3,a0 ; li a0,-2 ; beq *)
  zstep. zstep. zstep.
  destruct (Z.eq_dec rc (-2)) as [E2|N2].
  { ubt B0. try clear B0. apply K2. exact E2. }
  ubf B0. try clear B0.
  (* lw avail_in ; li a0,-5 ; bnez *)
  zstep. rewrite (sx32_small ai) by lia. zstep. zstep.
  destruct (Z.eq_dec ai 0) as [A0|AN].
  2: { ubt B1. try clear B1. apply K5; [exact N2 | left; exact AN]. }
  ubf B1. try clear B1.
  (* ld block_start ; lwu strstart ; sgtz ; sub ; slt ; bne (the subtraction's overflow trap) *)
  zstep. zstep. rewrite ?(zx32_smallP ss) by lia. step. step. step. step. rewrite (sub_trap_ok ss bs) by lia. cbn [negb].
  (* lwu lookahead ; add ; slt ; slti ; bne (the addition's overflow trap) ; bnez *)
  step. rewrite ?(zx32_smallP la) by lia. step. step. step. step.
  rewrite !sub_bs_la_eq, !sub_bs_eq. rewrite (add_trap_ok ss bs la) by lia. cbn [negb].
  zstep.
  destruct (Z.eq_dec (ss - bs + la) 0) as [S0|SN].
  2: { ubt B4. try clear B4. apply K5; [exact N2 | right; exact SN]. }
  ubf B4. try clear B4.
  (* mv a1,s4 ; mv a2,s5 ; lw level ; bne a0,s4 ; j *)
  zstep. zstep. zstep. rewrite (sx32_small lv1) by lia. zstep.
  destruct (Z.eq_dec lv1 nl) as [EL|NL].
  - ubf B5. try clear B5. zstep. apply KSAME; assumption.
  - ubt B5. try clear B5. apply KSW; assumption.
Qed.

(* ===================================================================== *)
(** ** the level switch *)

(** + 0x110 (no flush): beq old level, level *)
Lemma dp_sw0 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (lv nl strategy : Z),
  0 <= lv <= 9 -> 0 <= nl <= 9 ->
  (lv = nl -> evt psegs Q
     (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 lv) (Z_to_bv 64 nl) (Z_to_bv 64 strategy) a3 a4 a5 a6 a7
              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
         F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x258))) fc None m (seg_rom psegs))) ->
  (lv <> nl -> evt psegs Q
     (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 lv) (Z_to_bv 64 nl) (Z_to_bv 64 strategy) a3 a4 a5 a6 a7
              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
         F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x114))) fc None m (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 lv) (Z_to_bv 64 nl) (Z_to_bv 64 strategy) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x110))) fc None m (seg_rom psegs)).
Proof.
  intros until strategy. intros LVR NLR KS KD.
  zstep. destruct (Z.eq_dec lv nl) as [E|N].
  - ubt B0. try clear B0. apply KS. exact E.
  - ubf B0. try clear B0. apply KD. exact N.
Qed.

(** + 0x114 (old level <> level): from level 0 with matches, slide_hash (matches 1; back at + 0x144, a jump to + 0x21c)
    or CLEAR_HASH's head[hash_size - 1] = 0 and memset of the rest (matches 2; zlib 1.4,                  , read in
    the 1.4 UBSan ELF at deflate+0x62c / deflate+0x630: the memset returns to + 0x218, where CLEAR_HASH's `s->slid = 0` is stored
    (dp_slid218) before + 0x21c; the offset map had written + 0x21c), then + 0x21c (matches := 0); otherwise straight
    to the row stores at + 0x228. s1 is &s->matches from here on. *)
Lemma dp_sw : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s1 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (s lv nl strategy mt hs ph : Z) (jlast : word),
  mem_inv psegs m -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  0 <= lv <= 9 -> 0 <= nl <= 9 -> lv <> nl ->
  ro_cells psegs m (s + AddrU.o_deflate_state__matches) [C4 (Z_to_bv 64 mt)] -> 0 <= mt <= 2 ->
  ro_cells psegs m (s + AddrU.o_deflate_state__hash_size) [C4 (Z_to_bv 64 hs)] -> 1 <= hs < 2^31 ->
  ro_cells psegs m (s + AddrU.o_deflate_state__head) [C8 (Z_to_bv 64 ph)] ->
  0 < ph -> ph mod 2 = 0 -> ph + 2 * hs <= 2^64 ->
  (lv = 0 -> mt = 2 -> rw_cells psegs m (ph + 2 * (hs - 1)) [C2 jlast]) ->
  ((lv <> 0 \/ mt = 0) -> forall (a0' s1' a3' a4' a5' : word),
     evt psegs Q
       (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 s) s1' a0' (Z_to_bv 64 nl) (Z_to_bv 64 strategy) a3' a4' a5' a6 a7
                (Z_to_bv 64 AddrU.d_configuration_table) (Z_to_bv 64 (2^64 - 1 - AddrU.d_configuration_table)) s4 s5
                s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x228))) fc None m (seg_rom psegs))) ->
  (lv = 0 -> mt = 1 -> forall (a3' : word),
     evt psegs Q
       (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x144))) sp gp tp t0 t1 t2 (Z_to_bv 64 s)
                (Z_to_bv 64 (s + AddrU.o_deflate_state__matches)) (Z_to_bv 64 s) (Z_to_bv 64 nl) (Z_to_bv 64 strategy)
                a3' a4 a5 a6 a7
                (Z_to_bv 64 AddrU.d_configuration_table) (Z_to_bv 64 (2^64 - 1 - AddrU.d_configuration_table))
                (Z_to_bv 64 nl) (Z_to_bv 64 strategy) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrU.f_slide_hash) fc None m (seg_rom psegs))) ->
  (lv = 0 -> mt = 2 -> forall (m1 : mem) (a4' a5' a6' : word),
     mem_inv psegs m1 -> munch [(ph + 2 * (hs - 1), ph + 2 * hs)] m m1 -> wmono psegs m m1 ->
     rw_cells psegs m1 (ph + 2 * (hs - 1)) [C2 (Z_to_bv 64 0)] ->
     evt psegs Q
       (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x218))) sp gp tp t0 t1 t2 (Z_to_bv 64 s)
                (Z_to_bv 64 (s + AddrU.o_deflate_state__matches)) (Z_to_bv 64 ph) (Z_to_bv 64 0)
                (Z_to_bv 64 (2 * (hs - 1))) (Z_to_bv 64 (2 * (hs - 1))) a4' a5' a6' a7
                (Z_to_bv 64 AddrU.d_configuration_table) (Z_to_bv 64 (2^64 - 1 - AddrU.d_configuration_table))
                (Z_to_bv 64 nl) (Z_to_bv 64 strategy) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrU.f_memset) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 s) s1 (Z_to_bv 64 lv) (Z_to_bv 64 nl) (Z_to_bv 64 strategy) a3 a4 a5 a6 a7
             (Z_to_bv 64 AddrU.d_configuration_table) (Z_to_bv 64 (2^64 - 1 - AddrU.d_configuration_table)) s4 s5
             s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x114))) fc None m (seg_rom psegs)).
Proof.
  intros until jlast. intros MI SR SH S8 LVR NLR LNE CMT MTR CHS HSR CHD PH0 PH2 PHH CLAST K224 KSL KMS.
  (* bnez old level *)
  zstep. destruct (Z.eq_dec lv 0) as [L0|LN].
  2: { ubt B0. try clear B0. apply K224. left; exact LN. }
  ubf B0. try clear B0.
  (* lui ; addiw ; add (s1 = &s->matches) ; lw matches ; beqz *)
  zstep. zstep. zstep. zstep. rewrite (sx32_small mt) by lia. zstep.
  destruct (Z.eq_dec mt 0) as [M0|MN].
  { ubt B1. try clear B1. apply K224. right; exact M0. }
  ubf B1. try clear B1.
  (* li a3,1 ; bne *)
  zstep. zstep.
  destruct (Z.eq_dec mt 1) as [M1|M2].
  - (* slide_hash: mv s4,a1 ; mv s5,a2 ; mv a0,s0 ; jal *)
    ubf B2. try clear B2. do 4 zstep. apply KSL; assumption.
  - (* CLEAR_HASH: lw hash_size ; ld head ; addi ; slli ; srli ; add ; bltu (no wrap) ; snez ; seqz ; xor ; beqz (the
       p + i guard) ; beqz head ; mv s4,a1 ; andi ; bnez (alignment) ; mv s5,a2 ; sh zero ; mv a2,a3 ; jal memset *)
    assert (MT2 : mt = 2) by lia. pose proof (CLAST L0 MT2) as CL.
    pose proof (munch_refl [(ph + 2 * (hs - 1), ph + 2 * hs)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    ubt B2. try clear B2.
    zstep. rewrite (sx32_small hs) by lia. zstep. zstep. zstep. zstep. rewrite (lsl32_srl31 hs) in * by lia.
    zstep. zstep. ubf B3. try clear B3.
    zstep. zstep. zstep. rewrite (ptr_guard_xor ph (ph + 2 * (hs - 1))) by lia. zstep. ubf B4. try clear B4.
    zstep. ubf B5. try clear B5.
    zstep. zstep. zstep.
    br_f_by B6 ltac:(apply B6; change 1 with (Z.ones 1); rewrite Z.land_ones by lia; change (2 ^ 1) with 2;
                     Z.div_mod_to_equations; lia). try clear B6.
    remember (ph + 2 * (hs - 1)) as ha eqn:Eha in *.
    zstep. zstep. zstep. zstep.
    subst ha.
    replace (Z.land (ph + 2 * (hs - 1)) 1) with 0
      by (change 1 with (Z.ones 1); rewrite Z.land_ones by lia; change (2 ^ 1) with 2; Z.div_mod_to_equations; lia).
    eapply KMS; eassumption.
Qed.

(** + 0x144 (back from slide_hash): j + 0x218 *)
Lemma dp_j144 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x21c))) fc None m (seg_rom psegs)) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x144))) fc None m (seg_rom psegs)).
Proof. intros until t6. intros K. zstep. exact K. Qed.

(** + 0x218 (zlib 1.4; back from CLEAR_HASH's memset): slid := 0 (`sw zero,32(s1)`, the 4 bytes at s + 5960), on to
    + 0x21c *)
Lemma dp_slid218 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (s : Z) (jsl : list byte),
  mem_inv psegs m -> 0 < s -> s + 2^13 <= 2^64 ->
  rw_cells psegs m (s + 5960) [CB 4 jsl] ->
  (forall (m1 : mem), mem_inv psegs m1 -> munch [(s + 5960, s + 5964)] m m1 ->
     wmono psegs m m1 -> rw_cells psegs m1 (s + 5960) [C4 (Z_to_bv 64 0)] ->
     evt psegs Q
       (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 (s + AddrU.o_deflate_state__matches)) a0 a1 a2 a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x21c))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 (s + AddrU.o_deflate_state__matches)) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x218))) fc None m (seg_rom psegs)).
Proof.
  intros until jsl. intros MI SR SH CSL K.
  pose proof (munch_refl [(s + 5960, s + 5964)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  (* sw zero,32(s1) *)
  zstep. eapply K; eassumption.
Qed.

(** + 0x21c: matches := 0, then level / strategy back from s4 / s5, on to + 0x228 *)
Lemma dp_fin218 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (s nl strategy : Z) (jmt : word),
  mem_inv psegs m -> 0 < s -> s + 2^13 <= 2^64 ->
  rw_cells psegs m (s + AddrU.o_deflate_state__matches) [C4 jmt] ->
  (forall (m1 : mem), mem_inv psegs m1 -> munch [(s + 5928, s + 5932)] m m1 ->
     wmono psegs m m1 -> rw_cells psegs m1 (s + AddrU.o_deflate_state__matches) [C4 (Z_to_bv 64 0)] ->
     evt psegs Q
       (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 (s + AddrU.o_deflate_state__matches)) a0 (Z_to_bv 64 nl)
                (Z_to_bv 64 strategy) a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 nl) (Z_to_bv 64 strategy) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x228))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 (s + AddrU.o_deflate_state__matches)) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 (Z_to_bv 64 nl) (Z_to_bv 64 strategy) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x21c))) fc None m (seg_rom psegs)).
Proof.
  intros until jmt. intros MI SR SH CMT K.
  pose proof (munch_refl [(s + 5928, s + 5932)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  (* sw zero ; mv a2,s5 ; mv a1,s4 *)
  zstep. zstep. zstep. eapply K; eassumption.
Qed.

(** the return through the epilogue with Z_OK: the post of the paths that store the row (dp_set) or only the strategy
    (dp_same) *)
Definition dp_ok_post (F : bvmap 5 word) (fc : bv 32) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (lo : Z) (W : list (Z * Z)) (m : mem) (P : mem -> Prop) (ms' : machine_state) : Prop :=
  exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch W m m' /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ P m'.

(** + 0x254 (the level unchanged): li a0,0 ; strategy stored ; the epilogue *)
Lemma dp_same : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 a0 a1 a3 a4 a5 a6 a7
     ra' s0' s1' s2' s3' s4' s5' : word) (lo s strategy : Z) (j : list byte) (jst : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -64) -> lo + 64 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -64) [CB 8 j; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  0 < s -> s + 2^13 <= 2^64 -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  rw_cells psegs m (s + AddrU.o_deflate_state__strategy) [C4 jst] ->
  evt psegs (dp_ok_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
               [(s + 200, s + 204)] m
               (fun m' => rw_cells psegs m' (s + AddrU.o_deflate_state__strategy) [C4 (Z_to_bv 64 strategy)]))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 s) s1' a0 a1 (Z_to_bv 64 strategy)
             a3 a4 a5 a6 a7 s2' s3' s4' s5' s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x258))) fc None m (seg_rom psegs)).
Proof.
  intros until jst. intros MI ST LOSP FR SR SH SS CST.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(s + 200, s + 204)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  (* li a0,0 ; sw strategy ; j ; the epilogue *)
  zstep. zstep. zstep. do 9 zstep.
  apply evt_done. unfold dp_ok_post. do 15 eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
  split; [release_frame FR ST (bv_unsigned sp); exact ST|]. eassumption.
Qed.

(** + 0x224: level, the row's four fields and the strategy stored; the epilogue *)
Lemma dp_set : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 a0 a3 a4 a5 a6 a7
     ra' s1' s4' s5' : word) (lo s nl strategy : Z) (j : list byte) (jmc jml jlv jst jgd jnc : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -64) -> lo + 64 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -64) [CB 8 j; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  0 < s -> s + 2^13 <= 2^64 -> (s + 5968 <= lo \/ bv_unsigned sp <= s) -> 0 <= nl <= 9 ->
  ro_cells psegs m AddrU.d_configuration_table [CB 160 cfg_tab_bytes] ->
  (s + 5968 <= AddrU.d_configuration_table \/ AddrU.d_configuration_table + 160 <= s) ->
  rw_cells psegs m (s + AddrU.o_deflate_state__max_chain_length) [C4 jmc] ->
  rw_cells psegs m (s + AddrU.o_deflate_state__max_lazy_match) [C4 jml] ->
  rw_cells psegs m (s + AddrU.o_deflate_state__level) [C4 jlv] ->
  rw_cells psegs m (s + AddrU.o_deflate_state__strategy) [C4 jst] ->
  rw_cells psegs m (s + AddrU.o_deflate_state__good_match) [C4 jgd] ->
  rw_cells psegs m (s + AddrU.o_deflate_state__nice_match) [C4 jnc] ->
  evt psegs (dp_ok_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
               [(s + 188, s + 212)] m
               (fun m' => rw_cells psegs m' (s + AddrU.o_deflate_state__max_chain_length) [C4 (Z_to_bv 64 (cfg_chain nl))]
                          /\ rw_cells psegs m' (s + AddrU.o_deflate_state__max_lazy_match) [C4 (Z_to_bv 64 (cfg_lazy nl))]
                          /\ rw_cells psegs m' (s + AddrU.o_deflate_state__level) [C4 (Z_to_bv 64 nl)]
                          /\ rw_cells psegs m' (s + AddrU.o_deflate_state__strategy) [C4 (Z_to_bv 64 strategy)]
                          /\ rw_cells psegs m' (s + AddrU.o_deflate_state__good_match) [C4 (Z_to_bv 64 (cfg_good nl))]
                          /\ rw_cells psegs m' (s + AddrU.o_deflate_state__nice_match) [C4 (Z_to_bv 64 (cfg_nice nl))]))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 s) s1' a0 (Z_to_bv 64 nl) (Z_to_bv 64 strategy)
             a3 a4 a5 a6 a7 (Z_to_bv 64 AddrU.d_configuration_table) (Z_to_bv 64 (2^64 - 1 - AddrU.d_configuration_table))
             s4' s5' s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x228))) fc None m (seg_rom psegs)).
Proof.
  intros until jnc. intros MI ST LOSP FR SR SH SS NLR CTAB STB HMC HML HLV HST HGD HNC.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(s + 188, s + 212)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  pose proof (cfg_row_cell m nl CTAB NLR) as ROW.
  (* slli ; sw level ; bltu (the pointer guard) ; add ; four lhu ; four sw *)
  zstep. rewrite Z.shiftl_mul_pow2 in * by lia. zstep. zstep. ubf B0. try clear B0.
  zstep. remember (AddrU.d_configuration_table + nl * 16) as rb eqn:Erb in *.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. subst rb.
  (* li a0,0 ; sw strategy ; j ; the epilogue *)
  zstep. zstep. zstep. do 9 zstep.
  apply evt_done. unfold dp_ok_post. do 15 eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
  split; [release_frame FR ST (bv_unsigned sp); exact ST|].
  pose proof (cfg_row_range nl NLR) as (RG1 & RG2 & RG3 & RG4). rewrite !zx16_smallP in * by lia.
  repeat (split; [eassumption|]). eassumption.
Qed.

(* ===================================================================== *)
(** ** slide_hash(s) (deflate.c), the callee of the level switch: head[] then prev[] slid down by w_size *)

(** one entry, `(Pos)(m >= wsize ? m - wsize : NIL)` (DeflateLz.slide_hash_loop's step without its wrap16) *)
Definition slid (ws v : Z) : Z := if ws <=? v then v - ws else 0.

Lemma slid_range : forall ws v, 1 <= ws -> 0 <= v < 2^16 -> 0 <= slid ws v < 2^16.
Proof. intros ws v Hw Hv. unfold slid. destruct (Z.leb_spec ws v); lia. Qed.

Lemma swrap_small32 : forall x, -2^31 <= x < 2^31 -> bv_swrap 32 x = x.
Proof.
  intros x Hx. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

(** the loop's counter after addiw -1 *)
Lemma swrap_dec : forall n, 1 <= n <= 2^30 -> bv_swrap 32 (n + -1) = n - 1.
Proof. intros n Hn. apply swrap_small32. lia. Qed.

(** the walker's form of the entry's new value (lhu ; subw ; sltu ; addi -1 ; and) *)
Lemma slide_word : forall v ws, 0 <= v < 2^16 -> 1 <= ws <= 2^15 ->
  Z.land (Z.land (Z.b2z (v <? Z.land (bv_swrap 32 (v - ws)) 18446744073709551615) + -1) 18446744073709551615)
    (Z.land (bv_swrap 32 (v - ws)) 18446744073709551615) = slid ws v.
Proof.
  intros v ws Hv Hw. rewrite swrap_small32 by lia. unfold slid.
  destruct (Z.leb_spec ws v).
  - rewrite (land_pos64 (v - ws)) by lia. replace (v <? v - ws) with false by (symmetry; apply Z.ltb_ge; lia).
    cbn [Z.b2z]. change (Z.land (0 + -1) 18446744073709551615) with 18446744073709551615.
    rewrite Z.land_comm. apply land_pos64. lia.
  - rewrite (land_neg64 (v - ws)) by lia. replace (v <? v - ws + 2^64) with true by (symmetry; apply Z.ltb_lt; lia).
    reflexivity.
Qed.

(** a u16 store the walk made, as an E1 cell *)
Lemma rw_C2_cell : forall (m : mem) a v, rw_cells psegs m a [C2 (Z_to_bv 64 v)] -> MemRel.cell psegs m a 2 v.
Proof.
  intros m a v ((_ & B) & _). cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B.
  pose proof (bytes_at_rdn psegs m a _ 0 2 B ltac:(rewrite length_le2; lia)) as R.
  rewrite Z.add_0_r in R. unfold wa in R. unfold MemRel.cell, SymEx2Expr.zw.
  rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP.BridgeKit.rdn_conv. rewrite R. rewrite CellBridge.le2_Z_to_bv. reflexivity.
Qed.

(** an E1 u16 cell inside a writable range, as the walk's rw_cells (ZdReset2U.cell_rw_C2_in) *)
Lemma cell_rw_C2_inP : forall (m : mem) a v A n, MemRel.cell psegs m a 2 v -> wr_at psegs m A n ->
  A <= a -> a + 2 <= A + n -> 0 <= a -> rw_cells psegs m a [C2 (Z_to_bv 64 v)].
Proof.
  intros m a v A n C W H1 H2 H3. pose proof W as (WB0 & WB1 & _).
  split; [apply (CellBridge.cell_ro_cells_C2 psegs m a v C); lia|].
  cbn [cells_size csize]. apply (wr_at_sub m A n); first [exact W | lia].
Qed.

(** one step of the loop's array: entry n - 1 becomes slid *)
Lemma slide_cells_step : forall (m m' : mem) P hs n ws (f : Z -> Z),
  MemRel.cells psegs m P 2 2 hs (fun i => if i <? n then f i else slid ws (f i)) ->
  munch [(P + 2 * (n - 1), P + 2 * (n - 1) + 2)] m m' -> 1 <= n <= hs -> 0 <= P -> P + 2 * hs <= 2^64 ->
  MemRel.cell psegs m' (P + 2 * (n - 1)) 2 (slid ws (f (n - 1))) ->
  MemRel.cells psegs m' P 2 2 hs (fun i => if i <? n - 1 then f i else slid ws (f i)).
Proof.
  intros m m' P hs n ws f C MU Hn HP HPH C1 i Hi.
  destruct (Z.eq_dec i (n - 1)) as [->|Ni].
  - rewrite (proj2 (Z.ltb_ge (n - 1) (n - 1)) ltac:(lia)). exact C1.
  - replace (if i <? n - 1 then f i else slid ws (f i)) with (if i <? n then f i else slid ws (f i))
      by (destruct (Z.ltb_spec i n), (Z.ltb_spec i (n - 1)); first [reflexivity | lia]).
    eapply cell_munch; [apply (C i Hi) | exact MU | lia | cbn; lia | cbn [disjoint_from]; split; [lia | exact I]].
Qed.

Lemma slide_cells_all : forall (m : mem) P hs ws (f : Z -> Z),
  MemRel.cells psegs m P 2 2 hs (fun i => if i <? 0 then f i else slid ws (f i)) ->
  MemRel.cells psegs m P 2 2 hs (fun i => slid ws (f i)).
Proof.
  intros m P hs ws f C i Hi. specialize (C i Hi). cbv beta in C. rewrite (proj2 (Z.ltb_ge i 0) ltac:(lia)) in C. exact C.
Qed.

Lemma slide_cells_none : forall (m : mem) P hs ws (f : Z -> Z),
  MemRel.cells psegs m P 2 2 hs f -> MemRel.cells psegs m P 2 2 hs (fun i => if i <? hs then f i else slid ws (f i)).
Proof.
  intros m P hs ws f C i Hi. cbv beta. rewrite (proj2 (Z.ltb_lt i hs) ltac:(lia)). exact (C i Hi).
Qed.

(** an array of u16 E1 cells outside the stores' intervals is unchanged *)
Lemma cells2_munch : forall W (m m' : mem) P n (f : Z -> Z), MemRel.cells psegs m P 2 2 n f -> munch W m m' ->
  0 <= P -> P + 2 * n <= 2^64 -> (forall i, 0 <= i < n -> disjoint_from W (P + 2 * i) 2) -> MemRel.cells psegs m' P 2 2 n f.
Proof.
  intros W m m' P n f C MU HP HPn D i Hi.
  eapply cell_munch; [apply C; exact Hi | exact MU | lia | cbn; lia | exact (D i Hi)].
Qed.

(** + 0x38: the head loop, n entries still to slide (a2 = n, a3 = &head[n]) *)
Lemma sh_loop1 : forall (K : nat) (Q : machine_state -> Prop) (m0 m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (s ws hs ph n : Z) (fh : Z -> Z),
  Z.to_nat n = K -> 1 <= n <= hs -> hs <= 65536 -> 1 <= ws <= 32768 -> 0 < ph -> ph mod 2 = 0 -> ph + 2 * hs <= 2^47 ->
  (forall i, 0 <= i < hs -> 0 <= fh i < 2^16) ->
  mem_inv psegs m -> munch [(ph, ph + 2 * hs)] m0 m -> wmono psegs m0 m -> wr_at psegs m0 ph (2 * hs) ->
  MemRel.cells psegs m ph 2 2 hs (fun i => if i <? n then fh i else slid ws (fh i)) ->
  (forall (m1 : mem) (a2' a3' a6' a7' : word),
     mem_inv psegs m1 -> munch [(ph, ph + 2 * hs)] m0 m1 -> wmono psegs m0 m1 ->
     MemRel.cells psegs m1 ph 2 2 hs (fun i => slid ws (fh i)) ->
     evt psegs Q
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 s) (Z_to_bv 64 ws) a2' a3' (Z_to_bv 64 0) (Z_to_bv 64 3) a6' a7'
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrU.f_slide_hash + 0x64))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 s) (Z_to_bv 64 ws) (Z_to_bv 64 n) (Z_to_bv 64 (ph + 2 * n))
             (Z_to_bv 64 0) (Z_to_bv 64 3) a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_slide_hash + 0x38))) fc None m (seg_rom psegs)).
Proof.
  induction K as [K IH] using lt_wf_ind.
  intros Q m0 m F fc ra sp gp tp t0 t1 t2 s0 s1 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 s ws hs ph n fh
    HK HN HSR WSR PH0 PH2 PHH FR MI MU WM WR C KX.
  (* bltu (p >= 3) ; bnez (alignment) ; addi -2 *)
  zstep. ubf B0. try clear B0. zstep. ubf B1. try clear B1.
  zstep. replace (ph + 2 * n + -2) with (ph + 2 * (n - 1)) in * by lia.
  pose proof (FR (n - 1) ltac:(lia)) as FRn.
  assert (CN : rw_cells psegs m (ph + 2 * (n - 1)) [C2 (Z_to_bv 64 (fh (n - 1)))]).
  { eapply cell_rw_C2_inP; [| exact (wr_at_transport psegs m0 m _ _ WR WM) | lia | lia | lia].
    pose proof (C (n - 1) ltac:(lia)) as C1. cbv beta in C1. rewrite (proj2 (Z.ltb_lt (n - 1) n) ltac:(lia)) in C1.
    exact C1. }
  remember (ph + 2 * (n - 1)) as pa eqn:Epa in *.
  pose proof (munch_refl [(pa, pa + 2)] m) as MU1.
  (* lhu ; subw ; sltu ; addi ; and ; addiw ; sh ; bnez *)
  zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite (zx16_smallP (fh (n - 1))) in * by lia. rewrite (unsigned_lit (fh (n - 1))) in * by lia.
  rewrite (slide_word (fh (n - 1)) ws) in * by lia. rewrite (swrap_dec n) in * by lia.
  zstep. zstep. name_mem m2.
  pose proof (slid_range ws (fh (n - 1)) ltac:(lia) FRn) as SR1.
  assert (C' : MemRel.cells psegs m2 ph 2 2 hs (fun i => if i <? n - 1 then fh i else slid ws (fh i))).
  { subst pa. eapply slide_cells_step; [exact C | exact MU1 | lia | lia | lia | apply rw_C2_cell; eassumption]. }
  destruct (Z.eq_dec n 1) as [E1|N1].
  - ubf B2. try clear B2. eapply KX; [eassumption | eassumption | eassumption |].
    apply slide_cells_all. replace 0 with (n - 1) by lia. exact C'.
  - ubt B2. try clear B2. subst pa.
    eapply (IH (Z.to_nat (n - 1)) ltac:(lia) Q m0 m2 F fc ra sp gp tp t0 t1 t2 s0 s1 _ _ s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              s ws hs ph (n - 1) fh); first [reflexivity | lia | eassumption].
Qed.

(** + 0x90: the prev loop, n entries still to slide. zlib 1.4 (                 , read in the 1.4 UBSan ELF at
    deflate_stored+0x23c .. deflate_stored+0x264): a0 keeps the state for the store of slid after the loop, so the loop runs on a2 = &prev[n],
    a3 = prev's alignment bit, a4 = 3, a5 = n (1.3.1: a0, a2, a3, a4), and leaves at + 0xbc (the offset map had
    written + 0xcc, the ret) *)
Lemma sh_loop2 : forall (K : nat) (Q : machine_state -> Prop) (m0 m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (s ws pp n : Z) (fp : Z -> Z),
  Z.to_nat n = K -> 1 <= n <= ws -> 1 <= ws <= 32768 -> 0 < pp -> pp mod 2 = 0 -> pp + 2 * ws <= 2^47 ->
  (forall i, 0 <= i < ws -> 0 <= fp i < 2^16) ->
  mem_inv psegs m -> munch [(pp, pp + 2 * ws)] m0 m -> wmono psegs m0 m -> wr_at psegs m0 pp (2 * ws) ->
  MemRel.cells psegs m pp 2 2 ws (fun i => if i <? n then fp i else slid ws (fp i)) ->
  (forall (m1 : mem) (a2' a5' a6' a7' : word),
     mem_inv psegs m1 -> munch [(pp, pp + 2 * ws)] m0 m1 -> wmono psegs m0 m1 ->
     MemRel.cells psegs m1 pp 2 2 ws (fun i => slid ws (fp i)) ->
     evt psegs Q
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 s) (Z_to_bv 64 ws) a2' (Z_to_bv 64 0) (Z_to_bv 64 3) a5' a6' a7'
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrU.f_slide_hash + 0xbc))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 s) (Z_to_bv 64 ws) (Z_to_bv 64 (pp + 2 * n)) (Z_to_bv 64 0)
             (Z_to_bv 64 3) (Z_to_bv 64 n) a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_slide_hash + 0x90))) fc None m (seg_rom psegs)).
Proof.
  induction K as [K IH] using lt_wf_ind.
  intros Q m0 m F fc ra sp gp tp t0 t1 t2 s0 s1 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 s ws pp n fp
    HK HN WSR PP0 PP2 PPH FR MI MU WM WR C KX.
  (* bltu (p >= 3) ; bnez (alignment) ; addi -2 *)
  zstep. ubf B0. try clear B0. zstep. ubf B1. try clear B1.
  zstep. replace (pp + 2 * n + -2) with (pp + 2 * (n - 1)) in * by lia.
  pose proof (FR (n - 1) ltac:(lia)) as FRn.
  assert (CN : rw_cells psegs m (pp + 2 * (n - 1)) [C2 (Z_to_bv 64 (fp (n - 1)))]).
  { eapply cell_rw_C2_inP; [| exact (wr_at_transport psegs m0 m _ _ WR WM) | lia | lia | lia].
    pose proof (C (n - 1) ltac:(lia)) as C1. cbv beta in C1. rewrite (proj2 (Z.ltb_lt (n - 1) n) ltac:(lia)) in C1.
    exact C1. }
  remember (pp + 2 * (n - 1)) as pa eqn:Epa in *.
  pose proof (munch_refl [(pa, pa + 2)] m) as MU1.
  (* lhu ; subw ; sltu ; addi ; and ; addiw ; sh ; bnez *)
  zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite (zx16_smallP (fp (n - 1))) in * by lia. rewrite (unsigned_lit (fp (n - 1))) in * by lia.
  rewrite (slide_word (fp (n - 1)) ws) in * by lia. rewrite (swrap_dec n) in * by lia.
  zstep. zstep. name_mem m2.
  pose proof (slid_range ws (fp (n - 1)) ltac:(lia) FRn) as SR1.
  assert (C' : MemRel.cells psegs m2 pp 2 2 ws (fun i => if i <? n - 1 then fp i else slid ws (fp i))).
  { subst pa. eapply slide_cells_step; [exact C | exact MU1 | lia | lia | lia | apply rw_C2_cell; eassumption]. }
  destruct (Z.eq_dec n 1) as [E1|N1].
  - ubf B2. try clear B2. eapply KX; [eassumption | eassumption | eassumption |].
    apply slide_cells_all. replace 0 with (n - 1) by lia. exact C'.
  - ubt B2. try clear B2. subst pa.
    eapply (IH (Z.to_nat (n - 1)) ltac:(lia) Q m0 m2 F fc ra sp gp tp t0 t1 t2 s0 s1 _ _ s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              s ws pp (n - 1) fp); first [reflexivity | lia | eassumption].
Qed.

(** slide_hash's contract: back at ra with a0 .. a7 clobbered, head[] and prev[] slid, nothing else written. zlib 1.4
    (                 , read in the 1.4 UBSan ELF at deflate_stored+0x268 .. deflate_stored+0x274): slide_hash ends with `s->slid = 1`, a 4-byte
    store at s + 5960 (`lui ; add ; li a1,1 ; sw a1,1864(a0)`); the contract takes those 4 bytes and returns the cell *)
Definition slide_post (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (s ws hs ph pp : Z) (fh fp : Z -> Z) (m : mem) (ms' : machine_state) : Prop :=
  exists (a0' a1' a2' a3' a4' a5' a6' a7' : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(ph, ph + 2 * hs); (pp, pp + 2 * ws); (s + 5960, s + 5964)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ MemRel.cells psegs m' ph 2 2 hs (fun i => slid ws (fh i))
    /\ MemRel.cells psegs m' pp 2 2 ws (fun i => slid ws (fp i))
    /\ rw_cells psegs m' (s + 5960) [C4 (Z_to_bv 64 1)].

Lemma slide_hash_spec : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (s ws hs ph pp : Z) (fh fp : Z -> Z) (jsl : list byte),
  mem_inv psegs m -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  ro_cells psegs m (s + AddrU.o_deflate_state__w_size) [C4 (Z_to_bv 64 ws)] -> 1 <= ws <= 32768 ->
  ro_cells psegs m (s + AddrU.o_deflate_state__hash_size) [C4 (Z_to_bv 64 hs)] -> 1 <= hs <= 65536 ->
  ro_cells psegs m (s + AddrU.o_deflate_state__head) [C8 (Z_to_bv 64 ph)] ->
  ro_cells psegs m (s + AddrU.o_deflate_state__prev) [C8 (Z_to_bv 64 pp)] ->
  0 < ph -> ph mod 2 = 0 -> ph + 2 * hs <= 2^47 -> 0 < pp -> pp mod 2 = 0 -> pp + 2 * ws <= 2^47 ->
  (ph + 2 * hs <= pp \/ pp + 2 * ws <= ph) -> (s + 5968 <= ph \/ ph + 2 * hs <= s) ->
  (s + 5968 <= pp \/ pp + 2 * ws <= s) ->
  MemRel.cells psegs m ph 2 2 hs fh -> (forall i, 0 <= i < hs -> 0 <= fh i < 2^16) -> wr_at psegs m ph (2 * hs) ->
  MemRel.cells psegs m pp 2 2 ws fp -> (forall i, 0 <= i < ws -> 0 <= fp i < 2^16) -> wr_at psegs m pp (2 * ws) ->
  rw_cells psegs m (s + 5960) [CB 4 jsl] ->
  bv_unsigned ra mod 2 = 0 ->
  evt psegs (slide_post F fc ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 s ws hs ph pp fh fp m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 s) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrU.f_slide_hash) fc None m (seg_rom psegs)).
Proof.
  intros until jsl.
  intros MI SR SH S8 CWS WSR CHS HSR CHD CPV PH0 PH2 PHH PP0 PP2 PPH HPD SHD SPD HC HFR HW PC PFR PW CSL RA2.
  (* andi ; bnez (alignment) ; lwu hash_size ; ld head ; slli ; add ; bltu (no wrap) ; snez ; seqz ; xor ; beqz *)
  zstep. zstep. br_f_by B0 ltac:(apply B0; apply land7_mod8; lia). try clear B0.
  zstep. rewrite (zx32_smallP hs) in * by lia. zstep. zstep. zstep.
  rewrite Z.shiftl_mul_pow2 in * by lia. replace (hs * 2 ^ 1 + ph) with (ph + 2 * hs) in * by lia.
  zstep. ubf B1. try clear B1.
  zstep. zstep. zstep. rewrite (ptr_guard_xor ph (ph + 2 * hs)) by lia. zstep. ubf B2. try clear B2.
  (* lwu w_size ; andi (head's alignment bit) ; li a5,3 *)
  zstep. rewrite (zx32_smallP ws) in * by lia. zstep. zstep.
  replace (Z.land ph 1) with 0
    by (change 1 with (Z.ones 1); rewrite Z.land_ones by lia; change (2 ^ 1) with 2; Z.div_mod_to_equations; lia).
  (* the head loop *)
  eapply (sh_loop1 (Z.to_nat hs) _ m m F fc ra sp gp tp t0 t1 t2 s0 s1 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
            s ws hs ph hs fh eq_refl ltac:(lia) ltac:(lia) WSR PH0 PH2 PHH HFR MI (munch_refl _ m) (wmono_refl psegs m) HW
            (slide_cells_none m ph hs ws fh HC)).
  intros m1 b2 b3 b6 b7 MI1 MU1 WM1 HC1.
  (* + 0x64: ld prev ; slli ; add ; bltu (no wrap) ; snez ; seqz ; xor ; beqz ; andi (alignment bit) ; li a4,3 ; mv a5,a1 *)
  pose proof (ro_cells_transport psegs _ m m1 _ _ CPV MU1
                ltac:(cbn [disjoint_from]; simpl_sizes; split; [lia | exact I])) as CPV1.
  pose proof (cells2_munch _ m m1 pp ws fp PC MU1 ltac:(lia) ltac:(lia)
                ltac:(intros i Hi; cbn [disjoint_from]; split; [lia | exact I])) as PC1.
  zstep. zstep. zstep. rewrite Z.shiftl_mul_pow2 in * by lia. replace (ws * 2 ^ 1 + pp) with (pp + 2 * ws) in * by lia.
  zstep. ubf B3. try clear B3.
  zstep. zstep. zstep. rewrite (ptr_guard_xor pp (pp + 2 * ws)) by lia. zstep. ubf B4. try clear B4.
  zstep. zstep. zstep.
  replace (Z.land pp 1) with 0
    by (change 1 with (Z.ones 1); rewrite Z.land_ones by lia; change (2 ^ 1) with 2; Z.div_mod_to_equations; lia).
  (* the prev loop *)
  eapply (sh_loop2 (Z.to_nat ws) _ m1 m1 F fc ra sp gp tp t0 t1 t2 s0 s1 _ _ s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
            s ws pp ws fp eq_refl ltac:(lia) WSR PP0 PP2 PPH PFR MI1 (munch_refl _ m1) (wmono_refl psegs m1)
            (wr_at_transport psegs m m1 _ _ PW WM1) (slide_cells_none m1 pp ws ws fp PC1)).
  intros m2 c2 c5 c6 c7 MI2 MU2 WM2 PC2.
  (* the facts at m2, then one munch from m for the last store *)
  assert (HC2 : MemRel.cells psegs m2 ph 2 2 hs (fun i => slid ws (fh i))).
  { apply (cells2_munch _ m1 m2 ph hs _ HC1 MU2 ltac:(lia) ltac:(lia)).
    intros i Hi. cbn [disjoint_from]. split; [lia | exact I]. }
  assert (CSL1 : rw_cells psegs m1 (s + 5960) [CB 4 jsl])
    by (eapply rw_cells_transport; [exact CSL | exact MU1 | exact WM1 | cbn; lia]).
  assert (CSL2 : rw_cells psegs m2 (s + 5960) [CB 4 jsl])
    by (eapply rw_cells_transport; [exact CSL1 | exact MU2 | exact WM2 | cbn; lia]).
  assert (MU02 : munch [(ph, ph + 2 * hs); (pp, pp + 2 * ws); (s + 5960, s + 5964)] m m2).
  { apply (munch_trans _ m m1 m2).
    - eapply munch_weaken; [|exact MU1]. intros x Hx. cbn [outside] in Hx |- *. tauto.
    - eapply munch_weaken; [|exact MU2]. intros x Hx. cbn [outside] in Hx |- *. tauto. }
  pose proof (wmono_trans psegs m m1 m2 WM1 WM2) as WM02.
  clear MU1 MU2 WM1 WM2 CSL CSL1 CPV1 PC1 HC1.
  pose proof (munch_refl [(s + 5960, s + 5964)] m2) as MU3.
  (* + 0xbc (1.4): lui a1,1 ; add a0,a0,a1 ; li a1,1 ; sw a1,1864(a0) (slid := 1) ; ret *)
  zstep. zstep. zstep. zstep. name_mem m3.
  zstep. apply evt_done. unfold slide_post. do 9 eexists. split; [reflexivity|].
  split; [exact MU02|]. split; [exact WM02|]. split; [eassumption|].
  split.
  { apply (cells2_munch _ m2 m3 ph hs _ HC2 MU3 ltac:(lia) ltac:(lia)).
    intros i Hi. cbn [disjoint_from]. split; [lia | exact I]. }
  split; [|eassumption].
  apply (cells2_munch _ m2 m3 pp ws _ PC2 MU3 ltac:(lia) ltac:(lia)).
  intros i Hi. cbn [disjoint_from]. split; [lia | exact I].
Qed.

