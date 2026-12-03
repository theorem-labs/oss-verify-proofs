(*         (ZD2_P, deflateSetDictionary,           ): raw walks of deflateSetDictionary on the PLAIN image
   (AddrP.f_deflateSetDictionary, no trap), the twin of                      The plain build checks strm, zalloc and
   zfree before it opens its 64-byte frame, then the state, its status (the rodata bitmask for 57 .. 113, then 666,
   then 42) and the arguments. The window fills and the insert loop are D6P/SetDict6p*'s; the epilogue at + 0x4c
   returns a3. NEW.

   zlib 1.4 (                 ; read in the 1.4 plain ELF, deflateSetDictionary at crc32_combine+0x7c .. deflateInit2_+0x214,
                              ; the model row is Api14.deflateSetDictionary14_m). STATEMENT CHANGES, each a 1.4 code
   fact:
   - the frame saves s6 in the slot that was unwritten: ra, s0 .. s6 (sd_frame); the epilogue restores it;
   - s4 := &s->insert (s + 5932: `lui ; addw 1836 ; add`, + 0xac .. + 0xb8) in the argument checks, kept to the end;
     strm stays in a0 and is saved in s5 (1.3.1: s4);
   - a NEW check when wrap = 0 (+ 0x11c -> + 0x240): `block_start != (ulg)strstart` returns Z_STREAM_ERROR (the row's
     guard); sd_checks reads the two cells and has a continuation for wrap = 0 at + 0x24c;
   - at wrap = 1 the checksum is stored before the common setup (sd_adler stores it; 1.3.1's sd_adst is gone); the
     setup `lw w_size ; sw zero,wrap ; bltu` exists twice: + 0x120 (wrap <> 0: sd_pren, both sizes; no CLEAR_HASH) and
     + 0x24c (wrap = 0: sd_pre0, a long dictionary goes to CLEAR_HASH at + 0x258); w_size waits in a3 (1.3.1: a4);
   - after the memset (+ 0x290) the code also stores slid := 0 (`sw zero,28(s4)`, the 4 bytes at s + 5960): sd_mret
     takes and returns that cell; the dictionary length waits in s5 across the memset (1.3.1: s4). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.   (* the P build's address table: qualified names only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (* addr! : compound table addresses *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.   (* image free: br_t / br_f, sx32_small *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRawU ZdResetRawU ZdReset2RawU.   (* image free parts, qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks Require CkModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Ck Require CkStmtDP CkCallDP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation land_neg64 := ZdResetRawU.land_neg64.
#[local] Abbreviation lit_neq := ZdResetRawU.lit_neq.
#[local] Abbreviation lsl32_srl31 := ZdReset2RawU.lsl32_srl31.

Lemma land_pos64s : forall w, 0 <= w < 2^64 -> Z.land w 18446744073709551615 = w.
Proof. intros w Hw. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.

Lemma zext_swrap32s : forall z, Z.land (Z.land (bv_swrap 32 z) 18446744073709551615) 4294967295 = z mod 2^32.
Proof.
  intros z. change 18446744073709551615 with (Z.ones 64). change 4294967295 with (Z.ones 32).
  rewrite !Z.land_ones by lia. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with (2^32). change (2^32 `div` 2) with (2^31).
  rewrite <- Znumtheory.Zmod_div_mod; [| lia| lia| exists (2^32); reflexivity].
  rewrite Zminus_mod_idemp_l. replace (z + 2^31 - 2^31) with z by ring. reflexivity.
Qed.

Local Ltac uland K :=
  first [ lia | rewrite land_pos64s in K by lia; lia | rewrite land_neg64 in K by lia; lia
        | match type of K with context [Z.land ?w 18446744073709551615] =>
            destruct (Z_lt_le_dec w 0); [rewrite land_neg64 in K by lia | rewrite land_pos64s in K by lia]; lia end ].
Local Ltac ubt K := br_t_by K ltac:(uland K).
Local Ltac ubf K := br_f_by K ltac:(uland K).

(** the frame (1.4): s6 .. s0, ra *)
Definition sd_frame (ra s0 s1 s2 s3 s4 s5 s6 : word) : list cell :=
  [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(* ===================================================================== *)
(** ** the entry, the frame and the state checks *)

(** on an accepted status, the walk reaches + 0x9c (beqz dictionary) with the frame stored, s0 = the state, a0 = strm,
    a3 = Z_STREAM_ERROR, a4 = the status, and nothing else written *)
Lemma sd_entry : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv s st dp dl : Z) (za zf : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 64 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> 0 < s -> s + 2^13 <= 2^64 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ZdRawU.dstatus_ok st ->
  (forall (m0 : mem) (a5' a6' : word),
     mem_inv psegs m0 -> stk psegs m0 lo (bv_unsigned sp + -64) ->
     rw_cells psegs m0 (bv_unsigned sp + -64) (sd_frame ra s0 s1 s2 s3 s4 s5 s6) ->
     munch [(bv_unsigned sp + -64, bv_unsigned sp)] m m0 -> wmono psegs m m0 ->
     evt psegs Q
       (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 s) s1 (Z_to_bv 64 pv)
                (Z_to_bv 64 dp) (Z_to_bv 64 dl) (Z_to_bv 64 (-2)) (Z_to_bv 64 st) a5' a6' a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrP.f_deflateSetDictionary + 0x9c))) fc None m0 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 dl) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateSetDictionary) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH SR SH PVS SS ZA ZAN ZF ZFN SC SSt SST SOK K.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -64, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  assert (STR : -2^31 <= st < 2^31) by (unfold ZdRawU.dstatus_ok in SOK; cbn in SOK; lia).
  unfold sd_frame in K.
  carve_frame 64%nat ST.
  (* li a3,-2 ; beqz strm ; ld zalloc ; beqz ; ld zfree ; beqz *)
  zstep. zstep. br_f B0. try clear B0.
  zstep. zstep. br_f B1. try clear B1.
  zstep. zstep. br_f B2. try clear B2.
  (* 1.4: addi sp ; sd ra s0 s1 s2 s3 s4 s5 s6 *)
  do 9 zstep.
  (* ld state ; beqz ; ld strm ; beq *)
  zstep. zstep. br_f B3. try clear B3.
  zstep. zstep. br_t B4. try clear B4.
  (* + 0x78: lw status *)
  zstep. rewrite (sx32_small st) by lia.
  match goal with |- evt _ _ (MS _ _ _ _ _ ?M0 _) =>
    assert (TAIL : forall a5' a6' : word,
      evt psegs Q
        (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 s) s1 (Z_to_bv 64 pv)
                 (Z_to_bv 64 dp) (Z_to_bv 64 dl) (Z_to_bv 64 (-2)) (Z_to_bv 64 st) a5' a6' a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 (addr! (AddrP.f_deflateSetDictionary + 0x9c))) fc None M0 (seg_rom psegs)))
      by (intros a5' a6'; eapply K; eassumption)
  end.
  unfold ZdRawU.dstatus_ok in SOK. cbn [In] in SOK.
  destruct SOK as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; subst st.
  (* INIT 42: out of the bitmask's range; not 666; is 42; j *)
  1: { zstep. zstep. zstep. br_t B7. try clear B7. zstep. zstep. br_f B8. try clear B8.
       zstep. zstep. br_f B9. try clear B9. zstep. apply TAIL. }
  (* FINISH 666: out of range; is 666 *)
  7: { zstep. zstep. zstep. br_t B7. try clear B7. zstep. zstep. br_t B8. try clear B8. apply TAIL. }
  (* GZIP 57 .. BUSY 113: the rodata bitmask has the bit set *)
  all: zstep; zstep; zstep; br_f B7; try clear B7;
       zstep; zstep; zstep; zstep; zstep; br_f B8; try clear B8; apply TAIL.
Qed.

(** sd_ret_post with a fact [P] of the memory carried across the epilogue (it only loads) *)
Definition sdr_post (F : bvmap 5 word) (fc : bv 32) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo : Z)
    (v : Z) (W : list (Z * Z)) (m : mem) (P : mem -> Prop) (ms' : machine_state) : Prop :=
  exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 v) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3' t4' t5' t6')
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch ((bv_unsigned sp + -64, bv_unsigned sp) :: W) m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned sp) /\ P m'.

(** the epilogue at + 0x4c: ra, s0 .. s6 back, a0 = a3 = [v], return *)
Lemma sd_epi_P : forall (P : mem -> Prop) (m0 m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 x1 x8 x9 a0 a1 a2 a4 a5 a6 a7 x18 x19 x20 x21 x22
     t3 t4 t5 t6 : word) (lo v : Z) (W : list (Z * Z)),
  P m -> mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -64) -> lo + 64 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -64) (sd_frame ra s0 s1 s2 s3 s4 s5 s6) ->
  munch ((bv_unsigned sp + -64, bv_unsigned sp) :: W) m0 m -> wmono psegs m0 m -> -2^63 <= v < 2^63 ->
  evt psegs (sdr_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo v W m0 P)
    (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 x8 x9 a0 a1 a2 (Z_to_bv 64 v) a4 a5 a6 a7
             x18 x19 x20 x21 x22 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateSetDictionary + 0x4c))) fc None m (seg_rom psegs)).
Proof.
  intros until W. intros HP MI ST LOSP FR MU WM VR. unfold sd_frame in FR.
  pose proof (proj1 ST) as LO0.
  (* 1.4: ld ra s0 s1 s2 s3 s4 s5 s6 ; addi sp ; mv a0,a3 ; ret *)
  do 11 zstep.
  apply evt_done. unfold sdr_post. do 15 eexists.
  split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
  split; [release_frame FR ST (bv_unsigned sp); exact ST | exact HP].
Qed.

(* ===================================================================== *)
(** ** + 0x9c: the argument checks *)

(** the dictionary is non-NULL; wrap = 2, wrap = 1 off INIT_STATE, a lookahead, or (1.4) wrap = 0 with
    block_start <> strstart return Z_STREAM_ERROR through the epilogue at + 0x4c (a3 = -2); otherwise wrap = 1 goes to
    + 0xd0 (adler32), wrap = 0 to + 0x24c, any other wrap to + 0x120; s4 = &s->insert on the three. [sp] is the
    frame's sp *)
Lemma sd_checks : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra gp tp t0 t1 t2 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (sp s st dp dl pv w la bs ss : Z),
  mem_inv psegs m -> 0 < s -> s + 2^13 <= 2^64 -> 0 < dp < 2^64 -> -2^31 <= st < 2^31 ->
  -2^31 <= w < 2^31 -> 0 <= la < 2^31 -> -2^63 <= bs < 2^63 -> 0 <= ss < 2^31 ->
  ro_cells psegs m (s + AddrP.o_deflate_state__wrap) [C4 (Z_to_bv 64 w)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__lookahead) [C4 (Z_to_bv 64 la)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__block_start) [C8 (Z_to_bv 64 bs)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strstart) [C4 (Z_to_bv 64 ss)] ->
  ((w = 2 \/ (w = 1 /\ st <> 42) \/ la <> 0 \/ (w = 0 /\ bs <> ss)) ->
     forall a4' a5' s4' : word,
     evt psegs Q
       (MS (mkR ra (Z_to_bv 64 sp) gp tp t0 t1 t2 (Z_to_bv 64 s) s1 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 dl)
                (Z_to_bv 64 (-2)) a4' a5' a6 a7 s2 (Z_to_bv 64 w) s4' s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrP.f_deflateSetDictionary + 0x4c))) fc None m (seg_rom psegs))) ->
  (w = 1 -> st = 42 -> la = 0 ->
     evt psegs Q
       (MS (mkR ra (Z_to_bv 64 sp) gp tp t0 t1 t2 (Z_to_bv 64 s) s1 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 dl)
                (Z_to_bv 64 (-2)) (Z_to_bv 64 0) (Z_to_bv 64 42) a6 a7 s2 (Z_to_bv 64 1) (Z_to_bv 64 (s + 5932))
                s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrP.f_deflateSetDictionary + 0xd0))) fc None m (seg_rom psegs))) ->
  (w <> 1 -> w <> 2 -> w <> 0 -> la = 0 ->
     evt psegs Q
       (MS (mkR ra (Z_to_bv 64 sp) gp tp t0 t1 t2 (Z_to_bv 64 s) s1 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 dl)
                (Z_to_bv 64 (-2)) (Z_to_bv 64 0) (Z_to_bv 64 1) a6 a7 s2 (Z_to_bv 64 w) (Z_to_bv 64 (s + 5932))
                s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrP.f_deflateSetDictionary + 0x120))) fc None m (seg_rom psegs))) ->
  (w = 0 -> la = 0 -> bs = ss ->
     forall a4' a5' : word,
     evt psegs Q
       (MS (mkR ra (Z_to_bv 64 sp) gp tp t0 t1 t2 (Z_to_bv 64 s) s1 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 dl)
                (Z_to_bv 64 (-2)) a4' a5' a6 a7 s2 (Z_to_bv 64 0) (Z_to_bv 64 (s + 5932))
                s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrP.f_deflateSetDictionary + 0x24c))) fc None m (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra (Z_to_bv 64 sp) gp tp t0 t1 t2 (Z_to_bv 64 s) s1 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 dl)
             (Z_to_bv 64 (-2)) (Z_to_bv 64 st) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateSetDictionary + 0x9c))) fc None m (seg_rom psegs)).
Proof.
  intros until ss. intros MI S0 SH DPR STR WR LAR BSR SSR CW CLA CBS CSS KE K1 K0 KZ.
  (* beqz dictionary *)
  zstep. br_f B0. try clear B0.
  (* lw wrap ; li a5,2 ; beq *)
  zstep. rewrite (sx32_small w) by lia.
  zstep. zstep.
  destruct (Z.eq_dec w 2) as [W2|W2].
  { br_t B1. try clear B1. apply KE. left; exact W2. }
  rewrite (bv_eqb_neq _ _ (lit_neq w 2 ltac:(lia) ltac:(lia) W2)). cbv beta iota.
  (* 1.4: lui a5,1 ; addw s4,a5,1836 ; li a5,1 ; add s4,s0,s4 ; bne *)
  zstep. zstep. zstep. zstep. zstep.
  destruct (Z.eq_dec w 1) as [W1|W1].
  - subst w. br_f B2. try clear B2.
    (* li a5,42 ; bne status *)
    zstep. zstep.
    destruct (Z.eq_dec st 42) as [S42|S42].
    + subst st. br_f B3. try clear B3.
      (* lw lookahead ; bnez *)
      zstep. rewrite (sx32_small la) by lia. zstep.
      destruct (Z.eq_dec la 0) as [L0|L0].
      * subst la. br_f B4. try clear B4. exact (K1 eq_refl eq_refl eq_refl).
      * br_t B4. try clear B4. apply KE. right; right; left; exact L0.
    + rewrite (bv_eqb_neq _ _ (lit_neq st 42 ltac:(lia) ltac:(lia) S42)). cbn [negb]. cbv beta iota.
      apply KE. right; left; split; [reflexivity | exact S42].
  - rewrite (bv_eqb_neq _ _ (lit_neq w 1 ltac:(lia) ltac:(lia) W1)). cbn [negb]. cbv beta iota.
    (* + 0x114: lw lookahead ; bnez ; (1.4) beqz wrap *)
    zstep. rewrite (sx32_small la) by lia. zstep.
    destruct (Z.eq_dec la 0) as [L0|L0].
    2: { br_t B4. try clear B4. apply KE. right; right; left; exact L0. }
    subst la. br_f B4. try clear B4.
    zstep.
    destruct (Z.eq_dec w 0) as [W0|W0].
    + subst w. br_t B5. try clear B5.
      (* + 0x240: ld block_start ; lwu strstart ; bne *)
      zstep. zstep.
      replace (zx32 (Z_to_bv 64 ss)) with (Z_to_bv 64 ss)
        by (unfold zx32; rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus; change (2 ^ Z.of_N 64) with (2^64);
            rewrite (Z.mod_small ss (2^64)) by lia; rewrite (Z.mod_small ss (2^32)) by lia; reflexivity).
      zstep.
      destruct (Z.eq_dec bs ss) as [BE|BN].
      * subst bs. br_f B6. try clear B6. exact (KZ eq_refl eq_refl eq_refl _ _).
      * rewrite (bv_eqb_neq _ _ (lit_neq bs ss ltac:(lia) ltac:(lia) BN)). cbn [negb]. cbv beta iota.
        apply KE. right; right; right; split; [reflexivity | exact BN].
    + rewrite (bv_eqb_neq _ _ (lit_neq w 0 ltac:(lia) ltac:(lia) W0)). cbv beta iota.
      exact (K0 W1 W2 W0 eq_refl).
Qed.

(* ===================================================================== *)
(** ** + 0xd0: adler32 of the dictionary (wrap = 1) *)

(** a3 = strm->adler, s5 = strm, s1 = dictionary, s2 = dictLength, adler32(a3, dictionary, dictLength) (ra = + 0xe8),
    then a2 = dictLength, a1 = dictionary, a3 = the checksum, a0 = strm, (1.4) strm->adler = the checksum: + 0x120 *)
Lemma sd_adler : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra gp tp t0 t1 t2 s1 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (sp lo s dp pv ad a3v : Z) (d : list byte),
  @CkStmtDP.ck_libDP (PropExec.mkFP F fc) ->
  mem_inv psegs m -> stk psegs m lo sp -> AddrP.img_hi <= lo -> lo + 32 <= sp -> sp < 2^64 ->
  0 < pv -> pv + 112 <= 2^64 -> (pv + 112 <= lo \/ sp <= pv) ->
  bytes_at psegs m dp d -> 0 < dp -> dp + Z.of_nat (length d) <= lo -> Z.of_nat (length d) < 2^32 ->
  rw_cells psegs m (pv + AddrP.o_z_stream__adler) [C8 (Z_to_bv 64 ad)] -> 0 <= ad < 2^64 ->
  (forall (m1 : mem) (ra' t0' t1' t2' a4' a5' a6' a7' t3' t4' t5' t6' : word),
     mem_inv psegs m1 -> stk psegs m1 lo sp ->
     munch [(pv + AddrP.o_z_stream__adler, pv + AddrP.o_z_stream__adler + 8); (sp - 32, sp)] m m1 -> wmono psegs m m1 ->
     rw_cells psegs m1 (pv + AddrP.o_z_stream__adler) [C8 (Z_to_bv 64 (CkModel.adler32_z_model ad (map bv_unsigned d)))] ->
     evt psegs Q
       (MS (mkR ra' (Z_to_bv 64 sp) gp tp t0' t1' t2' (Z_to_bv 64 s) (Z_to_bv 64 dp) (Z_to_bv 64 pv)
                (Z_to_bv 64 dp) (Z_to_bv 64 (Z.of_nat (length d)))
                (Z_to_bv 64 (CkModel.adler32_z_model ad (map bv_unsigned d))) a4' a5' a6' a7'
                (Z_to_bv 64 (Z.of_nat (length d))) (Z_to_bv 64 1) s4 (Z_to_bv 64 pv) s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F (Z_to_bv 64 (addr! (AddrP.f_deflateSetDictionary + 0x120))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra (Z_to_bv 64 sp) gp tp t0 t1 t2 (Z_to_bv 64 s) s1 (Z_to_bv 64 pv) (Z_to_bv 64 dp)
             (Z_to_bv 64 (Z.of_nat (length d))) (Z_to_bv 64 a3v) a4 a5 a6 a7 s2 (Z_to_bv 64 1) s4
             s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateSetDictionary + 0xd0))) fc None m (seg_rom psegs)).
Proof.
  intros until d. intros CK MI ST LOHI LOSP SPH PV0 PVH PVS BY DP0 DPL DLR CAD ADR K.
  pose proof (proj1 ST) as LO0.
  (* ld a3, adler(a0) ; mv s5,a0 ; mv a0,a3 ; mv s1,a1 ; mv s2,a2 ; jal adler32 *)
  zstep. zstep. zstep. zstep. zstep. zstep.
  eapply evt_cut.
  { eapply (CkCallDP.adler32_evt F fc CK (Z_to_bv 64 (addr! (AddrP.f_deflateSetDictionary + 0xe8))) sp ad dp
              (Z.of_nat (length d)) (Z.of_nat (length d)) lo d m);
      [exact BY| reflexivity| lia| lia| lia| lia| rewrite Z.mod_small by lia; reflexivity| exact ST| lia| lia| lia
      | intros _; lia| exact MI| reflexivity]. }
  cbv beta. intros ms1 (t0a & t1a & t2a & a1a & a2a & a3a & a4a & a5a & a6a & a7a & t3a & t4a & t5a & t6a & m1 & E1 & MU1 & WM1
                       & MI1 & ST1).
  subst ms1.
  assert (CAD1 : rw_cells psegs m1 (pv + AddrP.o_z_stream__adler) [C8 (Z_to_bv 64 ad)])
    by (eapply rw_cells_transport; [exact CAD| exact MU1| exact WM1| cbn; lia]).
  assert (MU2 : munch [(pv + AddrP.o_z_stream__adler, pv + AddrP.o_z_stream__adler + 8); (sp - 32, sp)] m m1)
    by (eapply munch_weaken; [| exact MU1]; unfold sub_fp; cbn [outside]; intros; lia).
  clear MU1 CAD.
  (* mv a2,s2 ; mv a1,s1 ; mv a3,a0 ; mv a0,s5 ; (1.4) sd a3, adler(s5) ; j + 0x120 *)
  zstep. zstep. zstep. zstep. zstep. zstep.
  eapply K; eassumption.
Qed.

(* ===================================================================== *)
(** ** + 0x120 (wrap <> 0) / + 0x24c (wrap = 0): w_size, wrap = 0, the window-size test *)

(** + 0x120 (wrap was not 0): lw w_size ; sw zero,wrap ; bltu len,w_size. A short dictionary goes to + 0x140 (the
    setup), a long one to the tail at + 0x12c (no CLEAR_HASH) *)
Lemma sd_pren : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra gp tp t0 t1 t2 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 jw : word)
    (sp s dp len pv ws : Z),
  mem_inv psegs m -> 0 < s -> s + 2^13 <= 2^64 -> 0 <= len < 2^32 -> 0 < ws < 2^31 ->
  ro_cells psegs m (s + AddrP.o_deflate_state__w_size) [C4 (Z_to_bv 64 ws)] ->
  rw_cells psegs m (s + AddrP.o_deflate_state__wrap) [C4 jw] ->
  (forall m1 : mem, mem_inv psegs m1 -> munch [(s + 48, s + 52)] m m1 -> wmono psegs m m1 ->
     rw_cells psegs m1 (s + AddrP.o_deflate_state__wrap) [C4 (Z_to_bv 64 0)] ->
     (len < ws ->
        evt psegs Q
          (MS (mkR ra (Z_to_bv 64 sp) gp tp t0 t1 t2 (Z_to_bv 64 s) s1 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 len)
                   (Z_to_bv 64 ws) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 (addr! (AddrP.f_deflateSetDictionary + 0x140))) fc None m1 (seg_rom psegs)))
     /\ (ws <= len ->
        evt psegs Q
          (MS (mkR ra (Z_to_bv 64 sp) gp tp t0 t1 t2 (Z_to_bv 64 s) s1 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 len)
                   (Z_to_bv 64 ws) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 (addr! (AddrP.f_deflateSetDictionary + 0x12c))) fc None m1 (seg_rom psegs)))) ->
  evt psegs Q
    (MS (mkR ra (Z_to_bv 64 sp) gp tp t0 t1 t2 (Z_to_bv 64 s) s1 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 len)
             a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateSetDictionary + 0x120))) fc None m (seg_rom psegs)).
Proof.
  intros until ws. intros MI S0 SH LR WSR CWS CWR K.
  pose proof (munch_refl [(s + 48, s + 52)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* lw w_size ; sw zero,wrap *)
  zstep. rewrite (sx32_small ws) by lia.
  zstep.
  edestruct K as (K1 & K2); [eassumption | eassumption | eassumption | eassumption |].
  (* bltu len,w_size *)
  zstep.
  destruct (Z_lt_le_dec len ws) as [LT|GE].
  - ubt B0. try clear B0. exact (K1 LT).
  - ubf B0. try clear B0. exact (K2 GE).
Qed.

(** + 0x24c (wrap = 0, block_start = strstart): the same three instructions. A short dictionary goes to + 0x140; a
    long one to CLEAR_HASH at + 0x258 *)
Lemma sd_pre0 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra gp tp t0 t1 t2 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 jw : word)
    (sp s dp len pv ws : Z),
  mem_inv psegs m -> 0 < s -> s + 2^13 <= 2^64 -> 0 <= len < 2^32 -> 0 < ws < 2^31 ->
  ro_cells psegs m (s + AddrP.o_deflate_state__w_size) [C4 (Z_to_bv 64 ws)] ->
  rw_cells psegs m (s + AddrP.o_deflate_state__wrap) [C4 jw] ->
  (forall m1 : mem, mem_inv psegs m1 -> munch [(s + 48, s + 52)] m m1 -> wmono psegs m m1 ->
     rw_cells psegs m1 (s + AddrP.o_deflate_state__wrap) [C4 (Z_to_bv 64 0)] ->
     (len < ws ->
        evt psegs Q
          (MS (mkR ra (Z_to_bv 64 sp) gp tp t0 t1 t2 (Z_to_bv 64 s) s1 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 len)
                   (Z_to_bv 64 ws) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 (addr! (AddrP.f_deflateSetDictionary + 0x140))) fc None m1 (seg_rom psegs)))
     /\ (ws <= len ->
        evt psegs Q
          (MS (mkR ra (Z_to_bv 64 sp) gp tp t0 t1 t2 (Z_to_bv 64 s) s1 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 len)
                   (Z_to_bv 64 ws) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 (addr! (AddrP.f_deflateSetDictionary + 0x258))) fc None m1 (seg_rom psegs)))) ->
  evt psegs Q
    (MS (mkR ra (Z_to_bv 64 sp) gp tp t0 t1 t2 (Z_to_bv 64 s) s1 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 len)
             a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateSetDictionary + 0x24c))) fc None m (seg_rom psegs)).
Proof.
  intros until ws. intros MI S0 SH LR WSR CWS CWR K.
  pose proof (munch_refl [(s + 48, s + 52)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* lw w_size ; sw zero,wrap *)
  zstep. rewrite (sx32_small ws) by lia.
  zstep.
  edestruct K as (K1 & K2); [eassumption | eassumption | eassumption | eassumption |].
  (* bltu len,w_size *)
  zstep.
  destruct (Z_lt_le_dec len ws) as [LT|GE].
  - ubt B0. try clear B0. exact (K1 LT).
  - ubf B0. try clear B0. exact (K2 GE).
Qed.

(** + 0x258 (wrap = 0, a long dictionary): CLEAR_HASH's head[hash_size - 1] = 0, then memset(head, 0, 2 * (hash_size -
    1)) with ra = + 0x290, s1 = strm, s2 = dictionary, (1.4) s5 = len *)
Lemma sd_clear : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra gp tp t0 t1 t2 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 jlast : word)
    (sp s dp len pv hs ph : Z),
  mem_inv psegs m -> 0 < s -> s + 2^13 <= 2^64 ->
  ro_cells psegs m (s + AddrP.o_deflate_state__hash_size) [C4 (Z_to_bv 64 hs)] -> 1 <= hs < 2^31 ->
  ro_cells psegs m (s + AddrP.o_deflate_state__head) [C8 (Z_to_bv 64 ph)] ->
  0 < ph -> ph + 2 * hs <= 2^64 ->
  rw_cells psegs m (ph + 2 * (hs - 1)) [C2 jlast] ->
  (forall m1 : mem,
     mem_inv psegs m1 -> munch [(ph + 2 * (hs - 1), ph + 2 * hs)] m m1 -> wmono psegs m m1 ->
     rw_cells psegs m1 (ph + 2 * (hs - 1)) [C2 (Z_to_bv 64 0)] ->
     evt psegs Q
       (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_deflateSetDictionary + 0x290))) (Z_to_bv 64 sp) gp tp t0 t1 t2 (Z_to_bv 64 s)
                (Z_to_bv 64 pv) (Z_to_bv 64 ph) (Z_to_bv 64 0) (Z_to_bv 64 (2 * (hs - 1))) (Z_to_bv 64 ph)
                (Z_to_bv 64 (2 * (hs - 1))) (Z_to_bv 64 (ph + 2 * (hs - 1))) a6 a7 (Z_to_bv 64 dp) s3 s4
                (Z_to_bv 64 len) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrP.f_memset) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra (Z_to_bv 64 sp) gp tp t0 t1 t2 (Z_to_bv 64 s) s1 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 len)
             a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateSetDictionary + 0x258))) fc None m (seg_rom psegs)).
Proof.
  intros until ph. intros MI S0 SH CHS HSR CHD PH0 PHH CL K.
  pose proof (munch_refl [(ph + 2 * (hs - 1), ph + 2 * hs)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* lw hash_size ; ld head ; addi ; slli ; srli ; add *)
  zstep. rewrite (sx32_small hs) by lia. zstep. zstep. zstep. zstep. rewrite (lsl32_srl31 hs) in * by lia.
  zstep.
  (* sh zero *)
  remember (ph + 2 * (hs - 1)) as ha eqn:Eha in *.
  zstep.
  (* mv s1,a0 ; mv a0,a3 ; mv s2,a1 ; li a1,0 ; mv s5,a2 ; mv a2,a4 ; jal memset *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  subst ha.
  eapply K; eassumption.
Qed.

(** + 0x290 (back from memset): a2 = len, a1 = dictionary, a0 = strm, a3 = w_size, insert = block_start = strstart = 0,
    (1.4) slid = 0 (the 4 bytes at s + 5960, `sw zero,28(s4)`), on to the tail at + 0x12c *)
Lemma sd_mret : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 j1 j2 j3 : word) (jsl : list byte)
    (sp s dp len pv ws : Z),
  mem_inv psegs m -> 0 < s -> s + 2^13 <= 2^64 -> 0 < ws < 2^31 ->
  ro_cells psegs m (s + AddrP.o_deflate_state__w_size) [C4 (Z_to_bv 64 ws)] ->
  rw_cells psegs m (s + AddrP.o_deflate_state__insert) [C4 j1] ->
  rw_cells psegs m (s + 5960) [CB 4 jsl] ->
  rw_cells psegs m (s + AddrP.o_deflate_state__block_start) [C8 j2] ->
  rw_cells psegs m (s + AddrP.o_deflate_state__strstart) [C4 j3] ->
  (forall (m1 : mem),
     mem_inv psegs m1 ->
     munch [(s + 152, s + 160); (s + 172, s + 176); (s + 5932, s + 5936); (s + 5960, s + 5964)] m m1 ->
     wmono psegs m m1 ->
     rw_cells psegs m1 (s + AddrP.o_deflate_state__insert) [C4 (Z_to_bv 64 0)] ->
     rw_cells psegs m1 (s + 5960) [C4 (Z_to_bv 64 0)] ->
     rw_cells psegs m1 (s + AddrP.o_deflate_state__block_start) [C8 (Z_to_bv 64 0)] ->
     rw_cells psegs m1 (s + AddrP.o_deflate_state__strstart) [C4 (Z_to_bv 64 0)] ->
     evt psegs Q
       (MS (mkR ra (Z_to_bv 64 sp) gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 pv) (Z_to_bv 64 pv) (Z_to_bv 64 dp)
                (Z_to_bv 64 len) (Z_to_bv 64 ws) a4 a5 a6 a7 (Z_to_bv 64 dp) s3 (Z_to_bv 64 (s + 5932)) (Z_to_bv 64 len)
                s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrP.f_deflateSetDictionary + 0x12c))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra (Z_to_bv 64 sp) gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 pv) a0 a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 dp) s3 (Z_to_bv 64 (s + 5932)) (Z_to_bv 64 len) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateSetDictionary + 0x290))) fc None m (seg_rom psegs)).
Proof.
  intros until ws. intros MI S0 SH WSR CWS CI CSL CB CS K.
  pose proof (munch_refl [(s + 152, s + 160); (s + 172, s + 176); (s + 5932, s + 5936); (s + 5960, s + 5964)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  (* 1.4: mv a2,s5 ; mv a1,s2 ; mv a0,s1 ; lw w_size ; sw zero,0(s4) (insert) ; sw zero,28(s4) (slid) ;
     sd zero,block_start ; sw zero,strstart ; j + 0x12c *)
  zstep. zstep. zstep. zstep. rewrite (sx32_small ws) by lia. zstep. zstep. zstep. zstep. zstep.
  eapply K; eassumption.
Qed.

(** + 0x12c (a long dictionary): a1 = dictionary + (len - w_size), a2 = w_size, on to + 0x140 *)
Lemma sd_tail : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra gp tp t0 t1 t2 s0 s1 a0 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (sp dp len ws : Z),
  0 < ws -> ws <= len -> len < 2^32 -> 0 < dp -> dp + len <= 2^64 ->
  evt psegs Q
    (MS (mkR ra (Z_to_bv 64 sp) gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 (dp + (len - ws))) (Z_to_bv 64 ws) (Z_to_bv 64 ws)
             a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateSetDictionary + 0x140))) fc None m (seg_rom psegs)) ->
  evt psegs Q
    (MS (mkR ra (Z_to_bv 64 sp) gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 dp) (Z_to_bv 64 len) (Z_to_bv 64 ws) a4
             a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateSetDictionary + 0x12c))) fc None m (seg_rom psegs)).
Proof.
  intros until ws. intros WS0 WSL LEN DP0 DPH K.
  (* subw a2,a2,a3 ; slli ; srli ; add ; mv a2,a3 *)
  zstep. zstep. zstep.
  rewrite zext_swrap32s, (Z.mod_small (len - ws)) by lia.
  zstep. zstep.
  exact K.
Qed.

(** + 0x140: s2 = strm->next_in, s1 = strm->avail_in (lw), next_in = the dictionary's tail, (1.4) s5 = strm,
    avail_in = its length, a0 = s; then the call of fill_window at + 0x158 *)
Lemma sd_setup : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra gp tp t0 t1 t2 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ni : word)
    (sp s pv dp' n ai : Z),
  mem_inv psegs m -> 0 < pv -> pv + 112 <= 2^64 -> 0 <= n < 2^32 -> -2^31 <= ai < 2^31 ->
  rw_cells psegs m (pv + AddrP.o_z_stream__next_in) [C8 ni] ->
  rw_cells psegs m (pv + AddrP.o_z_stream__avail_in) [C4 (Z_to_bv 64 ai)] ->
  (forall m1 : mem,
     mem_inv psegs m1 -> munch [(pv, pv + 12)] m m1 -> wmono psegs m m1 ->
     rw_cells psegs m1 (pv + AddrP.o_z_stream__next_in) [C8 (Z_to_bv 64 dp')] ->
     rw_cells psegs m1 (pv + AddrP.o_z_stream__avail_in) [C4 (Z_to_bv 64 n)] ->
     evt psegs Q
       (MS (mkR ra (Z_to_bv 64 sp) gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 ai) (Z_to_bv 64 s) (Z_to_bv 64 dp')
                (Z_to_bv 64 n) a3 a4 a5 a6 a7 ni s3 s4 (Z_to_bv 64 pv) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrP.f_deflateSetDictionary + 0x158))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra (Z_to_bv 64 sp) gp tp t0 t1 t2 (Z_to_bv 64 s) s1 (Z_to_bv 64 pv) (Z_to_bv 64 dp') (Z_to_bv 64 n)
             a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateSetDictionary + 0x140))) fc None m (seg_rom psegs)).
Proof.
  intros until ai. intros MI PV0 PVH NR AIR CNI CAI K.
  pose proof (munch_refl [(pv, pv + 12)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* ld s2,next_in ; lw s1,avail_in ; sd a1,next_in ; mv s5,a0 ; sw a2,avail_in ; mv a0,s0 *)
  zstep. zstep. rewrite (sx32_small ai) by lia. zstep. zstep. zstep. zstep.
  eapply K; eassumption.
Qed.
