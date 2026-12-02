(*              (          , C' gate:              /                 ): ZdInitRawU's layer A walks, part 1 of 5 (cut at a
   segment boundary for the 240 s cap); ZdInitRawU.v re-exports every name. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.   (* the build's address table: qualified names only, never Import *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (* addr! : compound table addresses *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require InitMem.   (* rw_cells_recast *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdInitCellU.   (* sl, sl_len *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

Lemma swrap_id32 : forall z, -2^31 <= z < 2^31 -> bv_swrap 32 z = z.
Proof.
  intros z Hz. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

(** [negw] of a small int, as the walker writes it *)
Lemma negw_small : forall x, -2^31 < x < 2^31 -> bv_swrap 32 (0 - x mod 18446744073709551616) = - x.
Proof.
  intros x Hx. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

(** the z_stream as dsl.c's new_stream leaves it (= ZdStmtDU.fresh_zstream_cells) *)
Definition zs_fresh : list cell :=
  [CB 64 (repeat (Z_to_bv 8 0) 64); C8 (Z_to_bv 64 AddrU.f_fa_zalloc_hook); C8 (Z_to_bv 64 AddrU.f_fa_zfree_hook);
   C8 (Z_to_bv 64 0); CB 24 (repeat (Z_to_bv 8 0) 24)].
(** the same after deflateInit2_'s `strm->msg = Z_NULL` (+ 0x58), in the walker's split form: msg is its own cell *)
Definition zs_msg0 : list cell :=
  [CB 48 (firstn 48 (repeat (Z_to_bv 8 0) 64)); C8 (Z_to_bv 64 0); CB 8 (skipn 56 (repeat (Z_to_bv 8 0) 64));
   C8 (Z_to_bv 64 AddrU.f_fa_zalloc_hook); C8 (Z_to_bv 64 AddrU.f_fa_zfree_hook); C8 (Z_to_bv 64 0);
   CB 24 (repeat (Z_to_bv 8 0) 24)].

(** deflateInit2_'s frame. zlib 1.4 (                 ; read in the 1.4 UBSan ELF, deflateInit2_ at deflateSetDictionary+0x80:
    `add sp,sp,-80 ; sd ra,72(sp) .. sd s7,8(sp)`): 80 bytes, the NINE saved registers at sp - 72 (s7 is new),
    8 unwritten bytes below them (1.3.1: 64 bytes, eight registers). STATEMENT CHANGE in every lemma that names it. *)
Definition di_frame (j : list byte) (ra s0 s1 s2 s3 s4 s5 s6 s7 : word) : list cell :=
  [CB 8 j; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(* ===================================================================== *)
(** ** Segment 0b: from the parameter checks' common tail (+ 0xf8) to the first zalloc call (+ 0x160) *)

(** at + 0xf8: a1 = the level after Z_DEFAULT_COMPRESSION -> 6, a3 = windowBits without its wrapper bits (di_wb),
    s4 = the wrapper (di_wrap), a7 = 1 unless the wrapper is zlib's (the "8 needs a zlib wrapper" test), a2 = method *)
Lemma init2_seg0b : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 a0 : word)
    (pv lv w ml st0 wr f : Z),
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 ->
  rw_cells psegs m pv zs_msg0 ->
  0 <= lv <= 9 -> 8 <= w <= 15 -> 1 <= ml <= 9 -> 0 <= st0 <= 4 -> (f = 0 \/ f = 1) -> (w = 8 -> f = 0) ->
  (forall (t1' a3' a7' : word),
     evt psegs Q
       (MS (mkR ra sp gp tp (Z_to_bv 64 pv) t1' t2 (Z_to_bv 64 pv) s1 (Z_to_bv 64 0) (Z_to_bv 64 1) (Z_to_bv 64 5968)
                a3' (Z_to_bv 64 ml) (Z_to_bv 64 st0) (Z_to_bv 64 AddrU.f_fa_zalloc_hook) a7'
                (Z_to_bv 64 5968) (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 wr) (Z_to_bv 64 ml) (Z_to_bv 64 (if w =? 8 then 9 else w))
                s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrU.f_deflateInit2_ + 0x168))) fc None m (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp (Z_to_bv 64 pv) t1 t2 s0 s1 a0 (Z_to_bv 64 lv) (Z_to_bv 64 8) (Z_to_bv 64 w) (Z_to_bv 64 ml)
             (Z_to_bv 64 st0) (Z_to_bv 64 AddrU.f_fa_zalloc_hook) (Z_to_bv 64 f) s2 s3 s4 (Z_to_bv 64 wr) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateInit2_ + 0xfc))) fc None m (seg_rom psegs)).
(* zlib 1.4 (                 ; deflateSetDictionary+0x17c..deflateSetDictionary+0x1e8 in the 1.4 UBSan ELF): STATEMENT CHANGE, the register row: the
   wrapper is in s5 at + 0xfc (1.3.1: s4); at the zalloc call s2 = 5968 (the size, kept for the 1.4 memset),
   s3 = strategy, s4 = level, s5 = wrapper, s6 = memLevel, s7 = windowBits (1.3.1: s2 .. s6, one lower) *)
Proof.
  intros until f. intros PV0 PVH PV8 ZH LR WR MR SR FR F8 K. unfold zs_msg0 in ZH.
  (* li t1,9 ; bltu 9,level ; li t1,8 ; bne method,8 *)
  zstep. zstep. br_f B0. try clear B0.
  zstep. zstep. br_f B1. try clear B1.
  (* addiw a2,ml,-10 ; li t1,-9 ; bltu: memLevel in [1, 9] *)
  zstep. rewrite swrap_id32 by lia. zstep. zstep. br_f B2. try clear B2.
  (* addiw a2,w,-16 ; li t1,-8 ; bltu: w in [8, 15] *)
  zstep. rewrite swrap_id32 by lia. zstep. zstep. br_f B3. try clear B3.
  (* addi a2,w,-8 ; seqz ; and a7 ; bnez: w = 8 needs the zlib wrapper *)
  zstep. zstep. zstep.
  destruct (Z.eq_dec w 8) as [W8|W8].
  - subst w. rewrite (F8 eq_refl). rewrite ?Z.land_0_r. zstep. br_f B4. try clear B4.
    (* mv s5 ; mv s3 ; mv s2 ; li a0,8 ; bne w,8 ; li a3,9 *)
    zstep. zstep. zstep. zstep. zstep. br_f B5. try clear B5. zstep.
    (* 1.4: mv s7 ; mv s0 ; ld opaque ; lui ; addw s2 ; li a1,1 ; mv a2,s2 *)
    do 7 zstep. apply K.
  - replace (Z.b2z (w + -8 <? 1)) with 0 by (destruct (Z.ltb_spec (w + -8) 1); [lia|reflexivity]).
    rewrite Z.land_0_l. zstep. br_f B4. try clear B4.
    zstep. zstep. zstep. zstep. zstep. br_t B5. try clear B5.
    do 7 zstep. rewrite (proj2 (Z.eqb_neq w 8) W8) in K. apply K.
Qed.

(* ===================================================================== *)
(** ** Segment 0: from the entry to the first zalloc call, on parameters deflateInit2_ accepts *)

(** what Deflate.di_bad = false says about the arguments *)
Lemma di_ok_facts : forall level wb ml st0, di_bad level Z_DEFLATED wb ml st0 = false ->
  1 <= ml <= 9 /\ 0 <= st0 <= 4 /\ 0 <= di_level level <= 9 /\ 8 <= di_wb wb <= 15 /\ -15 <= wb
  /\ (di_wb wb = 8 -> di_wrap wb = 1).
Proof.
  intros level wb ml st0 H. unfold di_bad, di_chk, MAX_MEM_LEVEL, Z_FIXED, Z_DEFLATED in H.
  unfold di_level, di_wb, di_wrap, Z_DEFAULT_COMPRESSION in *.
  repeat (match goal with
          | H : context [?a <? ?b] |- _ => destruct (Z.ltb_spec a b)
          | H : context [?a =? ?b] |- _ => destruct (Z.eqb_spec a b)
          | |- context [?a <? ?b] => destruct (Z.ltb_spec a b)
          | |- context [?a =? ?b] => destruct (Z.eqb_spec a b)
          end; cbn [orb andb negb] in *; try discriminate); lia.
Qed.

(** the entry (prologue, version / stream_size / strm / hook checks, `strm->msg = Z_NULL`, level / windowBits /
    strategy) on to segment 0b, for every accepted parameter set. K gets the memory after the frame and msg stores *)
Lemma init2_seg0 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (lo pv level wb ml st0 : Z),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 80 <= bv_unsigned sp ->
  rw_cells psegs m pv zs_fresh -> 0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> (pv + 112 <= lo \/ bv_unsigned sp <= pv) ->
  -2^31 <= level < 2^31 -> -2^31 <= wb < 2^31 -> -2^31 <= ml < 2^31 -> -2^31 <= st0 < 2^31 ->
  di_bad level Z_DEFLATED wb ml st0 = false ->
  (forall (m1 : mem) (j : list byte) (t1' a3' a7' : word),
     mem_inv psegs m1 -> stk psegs m1 lo (bv_unsigned sp + -80) ->
     rw_cells psegs m1 (bv_unsigned sp + -80) (di_frame j ra s0 s1 s2 s3 s4 s5 s6 s7) ->
     rw_cells psegs m1 pv zs_msg0 ->
     munch [(bv_unsigned sp + -80, bv_unsigned sp); (pv + 48, pv + 56)] m m1 -> wmono psegs m m1 ->
     evt psegs Q
       (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp (Z_to_bv 64 pv) t1' t2 (Z_to_bv 64 pv) s1
                (Z_to_bv 64 0) (Z_to_bv 64 1) (Z_to_bv 64 5968) a3' (Z_to_bv 64 ml) (Z_to_bv 64 st0)
                (Z_to_bv 64 AddrU.f_fa_zalloc_hook) a7'
                (Z_to_bv 64 5968) (Z_to_bv 64 st0) (Z_to_bv 64 (di_level level)) (Z_to_bv 64 (di_wrap wb)) (Z_to_bv 64 ml)
                (Z_to_bv 64 (di_wb9 wb)) s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrU.f_deflateInit2_ + 0x168))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 level) (Z_to_bv 64 8) (Z_to_bv 64 wb)
             (Z_to_bv 64 ml) (Z_to_bv 64 st0) (Z_to_bv 64 AddrU.d_lit_zlib_version) (Z_to_bv 64 112)
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrU.f_deflateInit2_) fc None m (seg_rom psegs)).
Proof.
  intros until st0. intros MI ST LOSP ZS PV0 PVH PV8 PVS LR WR MR SR DB K.
  destruct (di_ok_facts _ _ _ _ DB) as (MLR & STR & DLR & DWR & W15 & W8).
  unfold di_frame in K. unfold zs_fresh in ZS. pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -80, bv_unsigned sp); (pv + 48, pv + 56)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  carve_frame 80%nat ST.
  (* prologue (1.4): addi sp,-80 ; nine sd ; mv t0,a0 *)
  do 11 zstep.
  (* li a0,-6 ; beqz version ; li t1,112 ; bne stream_size ; lbu ; li a7,'1' ; bne *)
  zstep. zstep. br_f B0. try clear B0.
  zstep. zstep. br_f B1. try clear B1.
  zstep. zstep. zstep. br_f B2. try clear B2.
  (* li a0,-2 ; beqz strm ; andi ; bnez (alignment trap) *)
  zstep. zstep. br_f B3. try clear B3.
  zstep. zstep. br_f_by B4 ltac:(apply B4; apply land7_mod8; lia). try clear B4.
  (* ld zalloc ; sd zero,48 (msg) ; beqz ; ld zfree ; beqz *)
  zstep. zstep. zstep. br_f B5. try clear B5.
  zstep. zstep. br_f B6. try clear B6.
  (* li a7,-1 ; beq level,-1 *)
  zstep. zstep.
  unfold di_level, di_wrap, di_wb9, di_wb in K, DLR, DWR, W8.
  destruct (Z.eq_dec level (-1)) as [L1|L1].
  - (* Z_DEFAULT_COMPRESSION: li a1,6 ; bgez wb *)
    br_t B7. try clear B7. zstep. zstep.
    rewrite (proj2 (Z.eqb_eq level Z_DEFAULT_COMPRESSION) L1) in K, DLR. cbv beta iota in K, DLR.
    destruct (Z_lt_le_dec wb 0) as [WN|WP].
    + (* wb < 0: raw deflate *)
      br_f B8. try clear B8.
      zstep. zstep. br_f B9. try clear B9.
      zstep. zstep. rewrite negw_small by lia.
      zstep. zstep. zstep. br_t B10. try clear B10.
      rewrite (proj2 (Z.ltb_lt wb 0) WN) in K, DWR, W8. cbv beta iota in K, DWR, W8.
      eapply (init2_seg0b Q _ F fc ra _ gp tp (Z_to_bv 64 0) _ t2 _ s1 s2 s3 s4 (Z_to_bv 64 0) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 _ pv 6 _ ml st0 0 1).
      all: try (exact ZS); try lia.
      intros t1' a3' a7'. exact (K _ _ t1' a3' a7' MI ST FR ZS MU WM).
    + br_t B8. try clear B8.
      zstep. zstep.
      destruct (Z_lt_le_dec 15 wb) as [WG|WL].
      * (* wb > 15: gzip *)
        br_f B9. try clear B9.
        zstep. rewrite swrap_id32 by lia.
        zstep. zstep. zstep. zstep. br_t B10. try clear B10.
        rewrite (proj2 (Z.ltb_ge wb 0) WP), (proj2 (Z.ltb_lt 15 wb) WG) in K, DWR, W8. cbv beta iota in K, DWR, W8.
        eapply (init2_seg0b Q _ F fc ra _ gp tp (Z_to_bv 64 0) _ t2 _ s1 s2 s3 s4 (Z_to_bv 64 0) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 _ pv 6 _ ml st0 2 1).
        all: try (exact ZS); try lia.
        intros t1' a3' a7'. exact (K _ _ t1' a3' a7' MI ST FR ZS MU WM).
      * (* 0 <= wb <= 15: zlib *)
        br_t B9. try clear B9.
        zstep. zstep. zstep. zstep. br_f B10. try clear B10.
        rewrite (proj2 (Z.ltb_ge wb 0) WP), (proj2 (Z.ltb_ge 15 wb) WL) in K, DWR, W8. cbv beta iota in K, DWR, W8.
        eapply (init2_seg0b Q _ F fc ra _ gp tp (Z_to_bv 64 0) _ t2 _ s1 s2 s3 s4 (Z_to_bv 64 0) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 _ pv 6 wb ml st0 1 0).
        all: try (exact ZS); try lia.
        intros t1' a3' a7'. exact (K _ _ t1' a3' a7' MI ST FR ZS MU WM).
  - br_f B7. try clear B7.
    rewrite (proj2 (Z.eqb_neq level Z_DEFAULT_COMPRESSION) L1) in K, DLR. cbv beta iota in K, DLR.
    zstep.
    destruct (Z_lt_le_dec wb 0) as [WN|WP].
    + br_t B8. try clear B8.
      zstep. zstep. br_f B9. try clear B9.
      zstep. zstep. rewrite negw_small by lia.
      zstep. zstep. zstep. br_t B10. try clear B10.
      rewrite (proj2 (Z.ltb_lt wb 0) WN) in K, DWR, W8. cbv beta iota in K, DWR, W8.
      eapply (init2_seg0b Q _ F fc ra _ gp tp (Z_to_bv 64 0) _ t2 _ s1 s2 s3 s4 (Z_to_bv 64 0) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 _ pv level _ ml st0 0 1).
      all: try (exact ZS); try lia.
      intros t1' a3' a7'. exact (K _ _ t1' a3' a7' MI ST FR ZS MU WM).
    + br_f B8. try clear B8.
      zstep. zstep.
      destruct (Z_lt_le_dec 15 wb) as [WG|WL].
      * br_f B9. try clear B9.
        zstep. rewrite swrap_id32 by lia.
        zstep. zstep. zstep. zstep. br_t B10. try clear B10.
        rewrite (proj2 (Z.ltb_ge wb 0) WP), (proj2 (Z.ltb_lt 15 wb) WG) in K, DWR, W8. cbv beta iota in K, DWR, W8.
        eapply (init2_seg0b Q _ F fc ra _ gp tp (Z_to_bv 64 0) _ t2 _ s1 s2 s3 s4 (Z_to_bv 64 0) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 _ pv level _ ml st0 2 1).
        all: try (exact ZS); try lia.
        intros t1' a3' a7'. exact (K _ _ t1' a3' a7' MI ST FR ZS MU WM).
      * br_t B9. try clear B9.
        zstep. zstep. zstep. zstep. br_f B10. try clear B10.
        rewrite (proj2 (Z.ltb_ge wb 0) WP), (proj2 (Z.ltb_ge 15 wb) WL) in K, DWR, W8. cbv beta iota in K, DWR, W8.
        eapply (init2_seg0b Q _ F fc ra _ gp tp (Z_to_bv 64 0) _ t2 _ s1 s2 s3 s4 (Z_to_bv 64 0) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 _ pv level wb ml st0 1 0).
        all: try (exact ZS); try lia.
        intros t1' a3' a7'. exact (K _ _ t1' a3' a7' MI ST FR ZS MU WM).
Qed.

(* ===================================================================== *)
(** ** The epilogue (+ 0x310): the eight saved registers back, the frame released, ret *)

Lemma init2_ret : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (ra' s0' s1' s2' s3' s4' s5' s6' s7' : word) (j : list byte) (lo : Z),
  stk psegs m lo (bv_unsigned sp + -80) -> lo + 80 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -80) (di_frame j ra s0 s1 s2 s3 s4 s5 s6 s7) ->
  evt psegs (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                               F (ret_pc ra) fc None m (seg_rom psegs) /\ stk psegs m lo (bv_unsigned sp))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5' s6'
             s7' s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateInit2_ + 0x320))) fc None m (seg_rom psegs)).
(* zlib 1.4 (                 ): the epilogue is at + 0x320 (fill_window+0x6c: nine `ld`, `add sp,sp,80`, `ret`). The offset
   map had put this pc at + 0x328 by position; the disassembly says + 0x320. STATEMENT CHANGE: pc, frame, s7. *)
Proof.
  intros until lo. intros ST LOSP FR. unfold di_frame in FR. pose proof (proj1 ST) as LO0.
  do 11 zstep.
  apply evt_done. split; [reflexivity|].
  release_frame FR ST (bv_unsigned sp). exact ST.
Qed.

(* ===================================================================== *)
(** ** The state struct as the init writes it: its 5968 grant bytes cut at every field deflateInit2_ stores *)

(* [sl] (a slice) and [sl_len]: ZdInitCellU *)

(** the grant's bytes in 36 pieces: the 23 fields deflateInit2_ stores (strm 0, status 8, pending_buf 16,
    pending_buf_size 24, wrap 48, gzhead 56, method 72, w_size 80, w_bits 84, w_mask 88, window 96, prev 112, head 120,
    hash_size 132, hash_bits 136, hash_mask 140, hash_shift 144, level 196, strategy 200, sym_buf 5888, lit_bufsize 5896,
    sym_end 5904, high_water 5952) and the runs between them (the 5684 bytes at 204 cut at the heap array, 3008: a nat literal of 5000
    or more is a [Nat.of_num_uint] term, which the stepper's size arithmetic does not reduce) *)
Definition di_pieces (b : list byte) : list cell :=
  [CB 8 (sl b 0 8); CB 4 (sl b 8 4); CB 4 (sl b 12 4); CB 8 (sl b 16 8); CB 8 (sl b 24 8); CB 16 (sl b 32 16);
   CB 4 (sl b 48 4); CB 4 (sl b 52 4); CB 8 (sl b 56 8); CB 8 (sl b 64 8); CB 1 (sl b 72 1); CB 7 (sl b 73 7);
   CB 4 (sl b 80 4); CB 4 (sl b 84 4); CB 4 (sl b 88 4); CB 4 (sl b 92 4); CB 8 (sl b 96 8); CB 8 (sl b 104 8);
   CB 8 (sl b 112 8); CB 8 (sl b 120 8); CB 4 (sl b 128 4); CB 4 (sl b 132 4); CB 4 (sl b 136 4); CB 4 (sl b 140 4);
   CB 4 (sl b 144 4); CB 48 (sl b 148 48); CB 4 (sl b 196 4); CB 4 (sl b 200 4);
   CB 2804 (sl b 204 2804); CB 2880 (sl b 3008 2880); CB 8 (sl b 5888 8); CB 4 (sl b 5896 4); CB 4 (sl b 5900 4); CB 4 (sl b 5904 4); CB 44 (sl b 5908 44);
   CB 8 (sl b 5952 8); CB 8 (sl b 5960 8)].
(* zlib 1.4 (                 ): the state is 5968 bytes and high_water sits at 5952 (1.3.1: 5952 bytes, high_water at
   5944): the run before it is 44 bytes (5908 .. 5952; bi_used at 5944 is inside it) and 8 bytes follow it (slid).
   The cut still follows the 1.3.1 store list; the 1.4 stores of segments 1 .. 4 may ask for more cuts. *)


Lemma firstn_add' : forall {A} n m (l : list A), firstn (n + m) l = firstn n l ++ firstn m (skipn n l).
Proof.
  induction n as [|n IH]; intros m l; [reflexivity|].
  destruct l as [|x l]; [destruct m; reflexivity|]. cbn. f_equal. apply IH.
Qed.

Lemma sl_cat : forall b o n o' k, o' = (o + n)%nat -> sl b o n ++ sl b o' k = sl b o (n + k).
Proof.
  intros b o n o' k ->. unfold sl. rewrite firstn_add'. f_equal. rewrite skipn_skipn.
  replace (n + o)%nat with (o + n)%nat by lia. reflexivity.
Qed.

Lemma di_pieces_split : forall (m : mem) S body, length body = 5968%nat ->
  rw_cells psegs m S [CB 5968 body] -> rw_cells psegs m S (di_pieces body).
Proof.
  intros m S body L H. eapply InitMem.rw_cells_recast; [exact H| | |].
  - unfold di_pieces. cbn [cells_wf cell_wf].
    repeat (split; [apply sl_len; rewrite L; apply Nat.leb_le; reflexivity|]). exact I.
  - unfold di_pieces. cbn [cells_bytes cbytes]. rewrite !app_nil_r.
    repeat (rewrite sl_cat by reflexivity).
    unfold sl. cbn [skipn]. apply firstn_all2. rewrite L. apply Nat.leb_le. reflexivity.
  - reflexivity.
Qed.

(** a branch the stepper may already have decided *)
Ltac bfo K := first [br_f K; try clear K | idtac].
Ltac bto K := first [br_t K; try clear K | idtac].
(** a branch on two literals *)
Ltac blit := lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      let v := eval vm_compute in c in change c with v; cbv_concl_iota
  end.
