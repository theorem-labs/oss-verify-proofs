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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdInitRawU0 () := KReplay.lz_vm "##@4I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z!sD/!sf24list!sF45Logic2eq!s`>3nat00C!tg<length!sF23Nat;of_num_uintK!sE16!u1%4uint01!sC27Decimal!sD%7!sD@;!sD@8!sD@:!sD@1C99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees3Lib4Step8rw_cellsC:!sqZ4D17b2DU5DUImg5psegsK!xQA2I!u-_5Cells4cell00K!spk5!u&B!w2a7InitMem?!w5'_recastC;!w<b2Zd;ZdInitRawU09di_piece!wI3!|T%3and01!tCnCellU2slK!}P@1!sEA2I!tz<0!{f@2!sD@6!sD@4!tC84True00!v@s6sl_lenC!tA78eq_ind_r!t_3Peano2le!#5/33Nat3add!#6G<bool00C56Stdlib5Arith8!sw$Na!sf%lebK!sfA1!sf?6leb_le!y|82eq!xa4!v}/!|Ya!}k%8!|T%wf!#8C;3appC4!u8'Lists4List;firstn_all2!sc,!sG%7ListDef6!sJ%!sE;5skipn!}rs6sl_cat!u&79app_nil_r!vYf;!vY%bytes!suf:!su%size".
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
  ltac2:(KReplay.run1z (kr_t_ZdInitRawU0 ()) [] "#'Kbp%1p%2p%3p%4p%5p'2g0000S10g000SS11g0011S12Q!s%1g001VO1O1O1S13!s/%O1O1g002;Q10Q11Q!s>%S14O1pB1000g002]g003;Q14O1S15g003[S16g0045S17g004TS18Q14f0O2g0054S19g005SS1:g0060S1;g006NS1<g006lS1=g007JS1>g007hS1?!t^,O1S1@O3g008Fg009QS1Af3f2g00:^S1Bg00;>S1Cg00<HS1DQ1@f1!tG$=RS1EQ1CO1O3O4g00>2Q1Af4f3Q1BQ1CQ!sS%2O2Q!sN+S1Fg00?GS1Gf2O1f0g00@aS1HQ16Q17Q!uO$g00A<S1I!tS$BOS1Jg00BnS1KQ!s%9J!uA,L!s/'MO1S1NO3S1OO2Q1N!uY$CMS1P!t9/Q1If2Q1NQ1LO3S1QO2!s0&RQ!sO8!tD/N!tD,S!s\&T!sf+U!sfES!sf,V!to$S1W!ty&S1X!sfE!s%/V!x?/!sz%Y!sp&Z!sz+[!szQY!sz5\Q1VO3S1]O2!s0&^!szQ!s%;\!t:3!tB,_!s1,`!v{&a!w,+b!tME`!sf,c!s\&d!sf+e!sfEc!sf,f!vg&g!vq+h!uuQf!uU5i!sp&j!sz+k!szQi!sz5l!s?$J!}#%mO2!s5/n!t+<lO1S1oQ1MO3S1pO2!s0&q!t]No!tX3r!w-&s!w8+t!suEr!sf,u!s\&v!sf+w!sfEu!sf,x!s\&y!sf+z!sfEx!sf,{!s\&|!sf+}!sfE{!sf,~!xB%20!xL'21!xLQ~O!vp0O1S2!sp'3!sz+4!szP22!sz55!sp&6!sz+7!szQ5!sz58!sp&9!sz+:!szQ8!sz5;!wL%2<!wV'2=!szD2;!sf,>!s\&?!sf+@!sfE>!sf,A!s\&B!sf+C!sfEA!sf,D!s\&E!sf+F!sfED!sf,G!s\&H!sf+I!sfEG!sf,JQ1`O3S2KO2!s0&L!zNQ!s%~!s%?2!#=y'!s${S2M!vp&N!vz+O!vzEM!sf,P!s\&!#?''2!#?'D2P!sf,SQ!u}D!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%^2SO1!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$iS2TO3S2UO2Q!s0%V!$gM~!$gMk!s%~!s%~!s%~!s%~!s%~!s%02T!zmE!s$~!s$>S2W!sKE!s$~!s$~!s$KS2XQ2WO3S2YO2!s0&Z!#3189Q1:Q1;Q1>!s%'!%3L02[!$xt%\!$x~']!spE<Q1=!sp4^!$q6%_!$q@'`!spB<g00ChS2aQ2a!su4b!sk&c!su+d!suCQ2ag00DF!sr4e!sh&f!sr+g!srF!vM7hQ1_O3S2iO2!s0&j!spD1;g00Dd!sr4k!w7&l!wA+m!srE=!vJ7n!sf&o!sp+pg00EBS2qO2S2rO2S2sO2S2tO2S2uO2S2vO2S2wO2S2xO2S2yO2S2zO2S2{O2S2|O2S2}O2S2~O2S30O2S31O2S32O2S33O2S34O2S35O2S36O2S37O2S38O2S39O2S3:O2S3;O2S3<O2S3=O2S3>O2S3?O2S3@O2S3AO2S3BO2S3CO2S3DO2S3EO2g00E^S3Ff2Q1JQ1Ng00G5S3G!v3$@Q17g00GSS3Hg00GmS3I!sM%O2S3Jf0O2i201npB0120!sY$!%&1%g00HDS3Kg00HdS3Lf1!%<x%IDS3MO3Q3Hf2f1O2!%=j$S3NQ3H!sK%Q16Q3KQ3L!sG%Q3MO3S3O!sO%Q3OQ3Hf3f2!sa'g00Id!s`%f1n20010!s#$12!s-%0i211m!tp$1!tv%S3P!ty&3NpB1!s>$1!s>$Qf0Q3JQ1@g00JGS3R!tW$MO2S3SO3i222H0pB2122!yG%f!wf$Tf1O6O4Q1HQ1RQ3EQ!vl%NQ1LQ!vg-Q3HQ3I!%<6%2S3Uf0O2!vX&3PQ!tK%UQ1@Q3SO3!t5&!t'0UQ3D!t'&S!t':S!t'&V!t'7V!t'?XQ3C!t'&VQ1N!t'7V!xg&W!t'7W!t'?[Q3B!t'&Y!t':Y!t'&X!t'7X!t'?^Q3A!t'&\Q1V!t'7\Q1VO2S3Y!t'7Y!t'?bQ3@!t'&`!w::`!w:&Z!t'7Z!t'?eQ3?!t'&c!t':c!t'&[!t'7[!t'?hQ3>!t'&f!w::f!w:&\!t'7\!t'?kQ3=!t'&i!t':i!t'&]!t'7]!t'?nQ3<!t'&!%=<'!t07!%=Y+2S3^!t57^!t5?qQ3;!t5&oQ1M!t07oQ1!~\$_!t'7_!t'?tQ3:!t'&r!xI:r!xI&`!t'7`!t'?wQ39!t'&u!t':u!t'&a!t'7a!t'?zQ38!t'&x!t':x!t'&b!t'7b!t'?}Q37!t'&{!t':{!t'&c!t'7c!t'>21Q36!t'&~!zS:~!zS&d!t'7d!t'?4Q35!t'%22!t'9!%?[$2S3e!t'7e!t'?7Q34!t'&5!t':5!t'&f!t'7f!t'?:Q33!t'&8!t':8!t'&g!t'7g!t'?=Q32!t'&;!x?9!%?v$2S3h!t'7h!t'?@Q31!t'&>!t':>!t'&i!t'7i!t'?CQ30!t'&A!t':A!t'&j!t'7j!t'?FQ2~!t'&D!t':D!t'&k!t'7k!t'?IQ2}!t'&G!t':G!t'&l!t'7l!t'?LQ2|!t'&JQ1`!t'7JQ1`O2S3m!t'7m!t'?OQ2{!t'&M!u0:M!u0&n!t'7n!t'?RQ2z!t'&P!t':P!t'&o!t'7o!t'?VQ2y!t'&SQ2T!t'7SQ2TO2S3p!t'7p!t'?ZQ2x!t'&XQ2W!t'7XQ2WO2S3q!t'7q!t'?]Q2w!t'&[!~]:[!~]&r!t'7r!t'?`Q2v!t'&^!w::^!w:&s!t'7s!t'?dQ2u!t'&b!t':b!t'&t!t'7t!t'?gQ2t!t'&e!t':e!t'&u!t'7u!t'?jQ2s!t'&hQ1_!t'7hQ1_O2S3v!t'7v!t'?mQ2r!t'&k!x?:k!x?&w!t'7w!t'?pQ2q!t'&n!t':n!t'&x!t'7x!t':g00JaO4!s$kg00K=S3y!%dt,NQ!%cL$!s7+LQ!%c2$!s7/T!s70NQ!%b+$!s7/Z!s70VQ!%`V$!sj/a!s73d!sj3g!s73j!s70!#FP%!%\d$!s<+MQ!%\?$!t$/s!s73v!s73y!s73|!tJ2!%YM$!s7/3!s736!s739!s{2!%VI$!s7/?!s73B!s73E!s73H!s70`Q!%Sf$!sH/N!s73!x,02TQ2U!s70WQ2Y!u13\!sj3_!s73c!s73f!s70_Q!#\\$!s{/l!s73oO!%kv,!s$kS3zO1eQ3yQ!%lg$!s3$GQ15Q2oQ15Q16Q15g00LIS3{!#]E%3!#Z,%3S3|Q!s</!%kt%3}!s<0!%kJ%3~!s<0!%jx%40!s<0!%j:%41!s<0!%iT%42!s<0!%hC%43!s<0!%gq%44!s<0!%gG%45!s<0!%fa%46!s<0!%e{-47!sA0!%e[%48!s<0!%dz%49!s<0!%dP%4:!s<0!%c~%4;!s<0!%cT%4<!s<0!%c&%4=!s</!%bD&4>!s<0!%a^%4?!s<0!%`x%4@!s<0!%`:%4A!s<0!%_h%4B!s<0!%_>%4C!s<0D!s<&D!s<0!%^B%4E!s<0!%]p%4F!s<0!%Zr%4G!s<0!%ZH%4H!s<0S!#v%$4I!s<0!#j>%4J!s<0!#ib%4K!s<0!#i-%4L!s<0!#hM%4M!s<0!#go%4N!s<0!#g;%4O!s<0!#f]%4Pf0!|yE!s$I!t-%f3!~I$4O1S4QO3O3i231lpB0123!}V%f2!}U+!ta&!}C+!}6+!}%+!|t+!|g+!|Z+!|M+!|@+!|3+!{~+!{l+!{_+!{R+!{E+!{8+!{'+!zv+!zi+!z\+!zO+!zB+!z5+!z$+!ys+!yf+!yY+!yL+!y?+!y2+!x}+!xp+!xc+!xV+!xI+!x<+4P!x?&!#k+$!s$kf0O3!wz/Q1I!#Aw$!#ei%NO2S4RO3S4S!x;~!x;~!x;~!x;V!};kf3!w}8h!w}$_Q4RO2S4TO3S4U!w}~!w}~!w}~!w}M!wti!wr:e!wr$LQ4TO2S4VO3S4W!wr~!wr~!wr~!wrD!wig!wg:b!wg'VO2S4XO3S4Y!wg~!wg~!wg~!wg;!w^e!w\:^!w\'XO2S4ZO3S4[!w\~!w\~!w\~!w\2!wSc!wQ:[!#>c%4ZO2S4\O3S4]!wQ~!wQ~!wQ~!wQ%!wHa!wF:XQ3IQ2WQ4\O2S4^O3S4_!wF~!wF~!wF{!w=_!w;:S!w;$TQ4^O2S4`O3S4a!w;~!w;~!w;r!w2]!w0:P!#88&`O2S4bO3S4c!w0~!w0~!w0i!w#[!v}:M!v}'bO2S4dO3S4e!v}~!v}~!v}`!vtY!vr:J!vr$`Q4dO2S4fO3S4g!vr~!vr~!vrW!viW!vg:G!z['fO2S4hO3S4i!vg~!vg~!vgN!v^U!v\:D!v\'hO2S4jO3S4k!v\~!v\~!v\E!vSS!vQ:A!vQ'jO2S4lO3S4m!vQ~!vQ~!vQ<!vHQ!vF:>!vF'lO2S4nO3S4o!vF~!vF~!vF3!v=O!v;:;!v;'nO2S4pO3S4q!v;~!v;~!v;&!v2M!v0:8!#P1&pO2S4rO3S4s!v0~!v0|!v#K!u}:5!u}'rO2S4tO3S4u!u}~!u}s!utI!ur:2!ur'tO2S4vO3S4w!ur~!urj!uiG!ug91~!ug'vO2S4xO3S4y!ug~!uga!u^E!u\:{!#5B&xO2S4zO3S4{!u\~!u\X!uSC!uQ:x!uQ'zO2S4|O3S4}!uQ~!uQO!uHA!uF:u!uF'|O2S4~O3S50!uF~!uFF!u=?!u;:r!u;'~O2S51O3S5!$#E~!$#E<!u2=!u0:o!u0$MQ51O2S53O3S54!u0~!u04!u#;!t}:l!t}$!$<:%53O2S55O3S56!u&~!u&'!ty9!tw:i!#6f%55O2S57O3S58!tr}!ti7!tg:f!tg'7O2S59O3S5:!tgt!t^5!t\:c!|G&59O2S5;O3S5<!t\k!tS3!tQ:`!tQ';O2S5=O3S5>!tQb!tH1!tF:\!tF$VQ5=O2S5?O3S5@!tFY!t=/!t;:Y!xd'?O2S5AO3S5B!t;P!t2,!t0:V!t0'AO2S5CO3S5D!t0G!t#'!s}:S!wd'CO2S5EO3S5F!s}>!st%!sr:N!sr'EO2S5GO3S5H!sr5f0!sg<J!uZ'GO2S5IO3S5J!sg+f0!s\,g00LfQ14Q5If2!si$!$Me+f0Q5I!$MZ31@Q5I!$N_86!$D0$MF!sw%g00MeQ14Q1Jf2!ud$2O3e!u;&5!s:$e!uC&1OQ5HO3g00NCS5K!u9%1N!u9%Q3R!t_$JO2O6O!#78&1QQ5FO3Q!sT%NQ1LQ1SQ5E!sT'U!sT1TQ5D!sT+S!sT$VQ5C!sT'V!sT1WQ5B!sT+V!t,$YQ5A!sT'W!sT1ZQ5@!sT+Y!sT$\Q5?!sT'X!sT1]Q5>!sT+\!t,$`Q5=!sT'Y!sT1aQ5<!sT+`!u-$cQ5;!sT'Z!sT1dQ5:!sT+c!sT$fQ59!sT'[!sT1gQ58!sT+f!u-$iQ57!sT'\!sT1jQ56!sT+i!sT$lQ55!sT']!sT1mQ54!sT+!$p6+1oQ53!sY'^!sY1pQ52!sY+oQ1MQ1rQ51!sT'_!sT1sQ50!sT+r!ua$uQ4~!sT'`!sT1vQ4}!sT+u!sT$xQ4|!sT'a!sT1yQ4{!sT+x!sT${Q4z!sT'b!sT1|Q4y!sT+{!sT$~Q4x!sT'c!sT020Q4w!sT+~Q1NQ22Q4v!sT'd!sT13Q4u!sT'!$lH$25Q4t!sT'e!sT16Q4s!sT+5!sT$8Q4r!sT'f!sT19Q4q!sT+8!sT$;Q4p!sT'g!sT1<Q4o!sT+;Q1LQ2>Q4n!sT'h!sT1?Q4m!sT+>!sT$AQ4l!sT'i!sT1BQ4k!sT+A!sT$DQ4j!sT'j!sT1EQ4i!sT+!$S'$GQ4h!sT'k!sT1HQ4g!sT+G!sT$JQ4f!sT'l!sT1KQ4e!sT+JQ1`Q2MQ4d!sT'm!sT1NQ4c!sT+M!t&$PQ4b!sT'n!sT1QQ4a!sT+P!sT$SQ4`!sT'o!sT1UQ4_!sT+SQ2TQ2XQ4^!sT'p!sT1YQ4]!sT+XQ2WQ2[Q4\!sT'q!sT1\Q4[!sT+[!xh$^Q4Z!sT'r!sT1_Q4Y!sT+^!u-$bQ4X!sT's!sT1cQ4W!sT+b!sT$eQ4V!sT't!sT1fQ4U!sT+e!sT$hQ4T!sT'u!sT1iQ4S!sT+hQ1_Q2kQ4R!sT'v!sT1lQ2!zp,k!u\$!$ak$!sT%w!sT/f2Q4QO3g00OZS5L!%/d%!sr,o!sE$Q!s@$Q2!wq$!#;6'P8S5MQ3zO1Q5MQ1FO1S5N!#;0,M!$Y$'Q!s>%!tO$g00QG!sT$O2O9i241HpB0124i251L!s1$5i264body!s4$6i271S!s1$7!s+$1o").
Qed.

(** a branch the stepper may already have decided *)
Ltac bfo K := first [br_f K; try clear K | idtac].
Ltac bto K := first [br_t K; try clear K | idtac].
(** a branch on two literals *)
Ltac blit := lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      let v := eval vm_compute in c in change c with v; cbv_concl_iota
  end.
