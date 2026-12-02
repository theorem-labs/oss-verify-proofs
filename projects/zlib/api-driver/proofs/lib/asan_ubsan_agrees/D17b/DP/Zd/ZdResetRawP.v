(*         (Part D, ZD_P_SMALLS,           ): raw walks of deflateResetKeep on the set-16 PLAIN image, the twin of
   DU/Zd/ZdResetRawU (            's;                              ). The plain build tests strm / zalloc / zfree
   before it opens the 32-byte frame (ra, s0, s1, U's layout), tests 42 and 666 with `beq`, has no UBSan check on the
   wrapper's negation (`bgez ; negw ; sw`), and returns through `li a1, 0 ; ... ; mv a0, a1`. The two calls are as on
   U: adler32 / crc32 with buf = Z_NULL (ZdBrP's null-call lemmas) and _tr_init (left to the caller: the walk stops
   at its entry and resumes at its return + 0xe8). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.   (* the P build's address table: qualified names only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (* addr! : compound table addresses *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRawU.   (* image-free names, imported by name *)
Import ZdRawU(dstatus_ok).
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import ZdRawP ZdSmallRawP ZdBrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Ck Require CkStmtDP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
Module OP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac dst_in := unfold dstatus_ok; cbn [In]; solve [ repeat (first [ left; reflexivity | right ]) ].   (*           (G08 speed): decide dstatus_ok of a literal without tauto over the context *)
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

(** the wrapper after the reset: a finished stream's negative wrap comes back positive *)
Definition rk_wrap (wr : Z) : Z := if wr <? 0 then - wr else wr.

(** the forms the walker gives `neg` / `negw` / `sext.w` of a small int *)
Lemma land_neg64 : forall w, -2^63 <= w < 0 -> Z.land w 18446744073709551615 = w + 2^64.
Proof. intros w Hw. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. Z.div_mod_to_equations. lia. Qed.

Lemma swrap_negw : forall w, -2^31 < w < 0 -> bv_swrap 32 (0 - (w + 2^64)) = - w.
Proof.
  intros w Hw. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

Lemma neg_bv : forall w, Z_to_bv 64 (0 + - (w + 2^64)) = Z_to_bv 64 (- w).
Proof.
  intros w. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. Z.div_mod_to_equations. lia.
Qed.

Lemma lit_neq : forall z c, -2^63 <= z < 2^63 -> 0 <= c < 2^63 -> z <> c -> Z_to_bv 64 z <> Z_to_bv 64 c.
Proof.
  intros z c Hz Hc Hne E. apply (f_equal (@bv_unsigned 64)) in E. rewrite !Z_to_bv_unsigned in E.
  unfold bv_wrap, bv_modulus in E. change (2 ^ Z.of_N 64) with 18446744073709551616 in E. Z.div_mod_to_equations. lia.
Qed.

Lemma swrap_id32a : forall z, -2^31 <= z < 2^31 -> bv_swrap 32 (z + 0) = z.
Proof.
  intros z Hz. rewrite Z.add_0_r. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

(* ===================================================================== *)
(** ** deflateResetKeep(strm): the entry, the frame and the state checks *)

(** on an accepted status, the walk reaches + 0x5c (li a1,2) with the frame stored and nothing else written *)
Lemma rk_entry : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv s st : Z) (za zf : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 32 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> dstatus_ok st ->
  (* zlib 1.4 (                 ; STATEMENT CHANGES on 1.4 code facts, plain ELF deflateSetDictionary+0x154 .. deflateSetDictionary+0x2a0,
                                ; the model row is Api14.deflateResetKeep14; as DU/Zd/ZdResetRawU): the frame holds
     s2 too; rk_body's continuation gets gzhead = 0, the level-0 matches value in s2 and return address + 0x108;
     rk_tail states the six stores after _tr_init *)
  (forall (m0 : mem) (a2' a3' a4' : word),
     mem_inv psegs m0 -> stk psegs m0 lo (bv_unsigned sp + -32) ->
     rw_cells psegs m0 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra] ->
     munch [(bv_unsigned sp + -32, bv_unsigned sp)] m m0 -> wmono psegs m m0 ->
     evt psegs Q
       (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 (Z_to_bv 64 s) s1 (Z_to_bv 64 pv) (Z_to_bv 64 (-2)) a2' a3' a4' a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrP.f_deflateResetKeep + 0x60))) fc None m0 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateResetKeep) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST SOK K.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  assert (STR : -2^31 <= st < 2^31) by (unfold dstatus_ok in SOK; cbn in SOK; lia).
  carve_frame 32%nat ST.
  (* li a1,-2 ; beqz strm ; ld zalloc ; beqz ; ld zfree ; beqz *)
  zstep. zstep. br_f B0. try clear B0.
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  (* addi sp ; sd ra ; sd s0 ; sd s1 ; sd s2 *)
  do 5 zstep.
  (* ld s0 = state ; beqz ; ld strm ; bne *)
  zstep. zstep. br_f B4. try clear B4.
  zstep. zstep. br_f B6. try clear B6.
  (* + 0x38: lw status *)
  zstep. rewrite (sx32_small st) by lia.
  match goal with |- evt _ _ (MS _ _ _ _ _ ?M0 _) =>
    assert (TAIL : forall a3' a4' : word,
      evt psegs Q
        (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 (Z_to_bv 64 s) s1 (Z_to_bv 64 pv) (Z_to_bv 64 (-2))
                 (Z_to_bv 64 st) a3' a4' a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 (addr! (AddrP.f_deflateResetKeep + 0x60))) fc None M0 (seg_rom psegs)))
      by (intros a3' a4'; eapply K; eassumption)
  end.
  unfold dstatus_ok in SOK. cbn [In] in SOK.
  destruct SOK as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; subst st.
  (* INIT 42: out of the bitmask's range: not 666, is 42 (beq) *)
  1: { zstep. zstep. zstep. br_t B7. try clear B7. zstep. zstep. br_f B8. try clear B8.
       zstep. zstep. br_t B9. try clear B9. apply TAIL. }
  (* FINISH 666 *)
  7: { zstep. zstep. zstep. br_t B7. try clear B7. zstep. zstep. br_t B8. try clear B8. apply TAIL. }
  (* GZIP 57 .. BUSY 113: the rodata bitmask has the bit set *)
  all: zstep; zstep; zstep; br_f B7; try clear B7;
       zstep; zstep; zstep; zstep; zstep; br_f B8; try clear B8; apply TAIL.
Qed.

(** a rejected status: Z_STREAM_ERROR through the epilogue at + 0xec; only the frame was written *)
Definition rk_bad_post (F : bvmap 5 word) (fc : bv 32) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo : Z)
    (m : mem) (ms' : machine_state) : Prop :=
  exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (-2)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(bv_unsigned sp + -32, bv_unsigned sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp).

(* 1.4: ld ra ; ld s0 ; ld s1 ; ld s2 ; addi sp ; mv a0,a1 ; ret *)
Ltac rk_ret_bad FR ST HI :=
  zstep; zstep; zstep; zstep; zstep; zstep; zstep;
  apply evt_done; unfold rk_bad_post; do 15 eexists;
  split; [reflexivity|];
  split; [eassumption|]; split; [eassumption|]; split; [eassumption|];
  release_frame FR ST HI; exact ST.

(*           (G08 speed, ENGINE-QED cut of rk_bad): rk_bad restated with ONE more premise, the status range, LAST
   (11 parts covering every st; p1 .. p10 split only their own range of the jump table);
   rk_bad itself keeps its statement and is proved from them below *)
Lemma rk_bad_p0 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv s st : Z) (za zf : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 32 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  (st < 57 \/ 113 < st) ->
  evt psegs (rk_bad_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateResetKeep) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST NOK STR RNG.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  carve_frame 32%nat ST.
  zstep. zstep. br_f B0. try clear B0.
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  do 5 zstep.
  zstep. zstep. br_f B4. try clear B4.
  zstep. zstep. br_f B6. try clear B6.
  zstep. rewrite (sx32_small st) by lia.
  assert (N42 : st <> 42) by (intros ->; apply NOK; dst_in).
  assert (N666 : st <> 666) by (intros ->; apply NOK; dst_in).
  zstep. zstep. zstep.
  destruct (Z_le_dec 57 st) as [L57|L57]; [destruct (Z_le_dec st 113) as [H113|H113]|].
  - exfalso; clear - L57 H113 RNG; lia.
  - br_t B7. try clear B7.
    zstep. zstep. br_f B9. try clear B9. zstep. zstep. br_f B10. try clear B10. zstep.
    rk_ret_bad FR ST (bv_unsigned sp).
  - (* a negative difference: the unsigned compare takes the branch *)
    assert (C : bv_ltu (Z_to_bv 64 56) (Z_to_bv 64 (st + -57)) = true).
    { unfold bv_ltu. rewrite (unsigned_lit 56) by lia. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
      change (2 ^ Z.of_N 64) with 18446744073709551616. apply Z.ltb_lt. Z.div_mod_to_equations. lia. }
    rewrite C. cbv beta iota.
    (* li a3,666 ; beq ; li a3,42 ; beq ; j: the comparisons of a possibly negative status, by hand *)
    zstep. zstep. rewrite (bv_eqb_neq _ _ (lit_neq st 666 ltac:(lia) ltac:(lia) N666)). cbv beta iota.
    zstep. zstep. rewrite (bv_eqb_neq _ _ (lit_neq st 42 ltac:(lia) ltac:(lia) N42)). cbv beta iota. zstep.
    rk_ret_bad FR ST (bv_unsigned sp).
Qed.

Lemma rk_bad_p1 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv s st : Z) (za zf : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 32 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  57 <= st <= 63 ->
  evt psegs (rk_bad_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateResetKeep) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST NOK STR RNG.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  carve_frame 32%nat ST.
  zstep. zstep. br_f B0. try clear B0.
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  do 5 zstep.
  zstep. zstep. br_f B4. try clear B4.
  zstep. zstep. br_f B6. try clear B6.
  zstep. rewrite (sx32_small st) by lia.
  assert (N42 : st <> 42) by (intros ->; apply NOK; dst_in).
  assert (N666 : st <> 666) by (intros ->; apply NOK; dst_in).
  zstep. zstep. zstep.
  destruct (Z_le_dec 57 st) as [L57|L57]; [destruct (Z_le_dec st 113) as [H113|H113]|].
  - br_f B7. try clear B7.
    assert (HIN : In st (map (fun k => 57 + Z.of_nat k) (seq 0 7)))
      by (apply in_map_iff; exists (Z.to_nat (st - 57)); split; [lia|]; apply in_seq; lia).
    vm_compute in HIN.
    repeat destruct HIN as [<-|HIN]; try contradiction; try (exfalso; apply NOK; dst_in).
    1-3: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; zstep; rk_ret_bad FR ST (bv_unsigned sp).
    all: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; zstep; rk_ret_bad FR ST (bv_unsigned sp).
  - exfalso; clear - H113 RNG; lia.
  - exfalso; clear - L57 RNG; lia.
Qed.

Lemma rk_bad_p2 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv s st : Z) (za zf : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 32 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  64 <= st <= 69 ->
  evt psegs (rk_bad_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateResetKeep) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST NOK STR RNG.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  carve_frame 32%nat ST.
  zstep. zstep. br_f B0. try clear B0.
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  do 5 zstep.
  zstep. zstep. br_f B4. try clear B4.
  zstep. zstep. br_f B6. try clear B6.
  zstep. rewrite (sx32_small st) by lia.
  assert (N42 : st <> 42) by (intros ->; apply NOK; dst_in).
  assert (N666 : st <> 666) by (intros ->; apply NOK; dst_in).
  zstep. zstep. zstep.
  destruct (Z_le_dec 57 st) as [L57|L57]; [destruct (Z_le_dec st 113) as [H113|H113]|].
  - br_f B7. try clear B7.
    assert (HIN : In st (map (fun k => 64 + Z.of_nat k) (seq 0 6)))
      by (apply in_map_iff; exists (Z.to_nat (st - 64)); split; [lia|]; apply in_seq; lia).
    vm_compute in HIN.
    repeat destruct HIN as [<-|HIN]; try contradiction; try (exfalso; apply NOK; dst_in).
    1-3: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; zstep; rk_ret_bad FR ST (bv_unsigned sp).
    all: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; zstep; rk_ret_bad FR ST (bv_unsigned sp).
  - exfalso; clear - H113 RNG; lia.
  - exfalso; clear - L57 RNG; lia.
Qed.

Lemma rk_bad_p3 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv s st : Z) (za zf : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 32 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  70 <= st <= 75 ->
  evt psegs (rk_bad_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateResetKeep) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST NOK STR RNG.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  carve_frame 32%nat ST.
  zstep. zstep. br_f B0. try clear B0.
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  do 5 zstep.
  zstep. zstep. br_f B4. try clear B4.
  zstep. zstep. br_f B6. try clear B6.
  zstep. rewrite (sx32_small st) by lia.
  assert (N42 : st <> 42) by (intros ->; apply NOK; dst_in).
  assert (N666 : st <> 666) by (intros ->; apply NOK; dst_in).
  zstep. zstep. zstep.
  destruct (Z_le_dec 57 st) as [L57|L57]; [destruct (Z_le_dec st 113) as [H113|H113]|].
  - br_f B7. try clear B7.
    assert (HIN : In st (map (fun k => 70 + Z.of_nat k) (seq 0 6)))
      by (apply in_map_iff; exists (Z.to_nat (st - 70)); split; [lia|]; apply in_seq; lia).
    vm_compute in HIN.
    repeat destruct HIN as [<-|HIN]; try contradiction; try (exfalso; apply NOK; dst_in).
    1-3: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; zstep; rk_ret_bad FR ST (bv_unsigned sp).
    all: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; zstep; rk_ret_bad FR ST (bv_unsigned sp).
  - exfalso; clear - H113 RNG; lia.
  - exfalso; clear - L57 RNG; lia.
Qed.

Lemma rk_bad_p4 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv s st : Z) (za zf : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 32 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  76 <= st <= 81 ->
  evt psegs (rk_bad_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateResetKeep) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST NOK STR RNG.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  carve_frame 32%nat ST.
  zstep. zstep. br_f B0. try clear B0.
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  do 5 zstep.
  zstep. zstep. br_f B4. try clear B4.
  zstep. zstep. br_f B6. try clear B6.
  zstep. rewrite (sx32_small st) by lia.
  assert (N42 : st <> 42) by (intros ->; apply NOK; dst_in).
  assert (N666 : st <> 666) by (intros ->; apply NOK; dst_in).
  zstep. zstep. zstep.
  destruct (Z_le_dec 57 st) as [L57|L57]; [destruct (Z_le_dec st 113) as [H113|H113]|].
  - br_f B7. try clear B7.
    assert (HIN : In st (map (fun k => 76 + Z.of_nat k) (seq 0 6)))
      by (apply in_map_iff; exists (Z.to_nat (st - 76)); split; [lia|]; apply in_seq; lia).
    vm_compute in HIN.
    repeat destruct HIN as [<-|HIN]; try contradiction; try (exfalso; apply NOK; dst_in).
    1-3: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; zstep; rk_ret_bad FR ST (bv_unsigned sp).
    all: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; zstep; rk_ret_bad FR ST (bv_unsigned sp).
  - exfalso; clear - H113 RNG; lia.
  - exfalso; clear - L57 RNG; lia.
Qed.

Lemma rk_bad_p5 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv s st : Z) (za zf : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 32 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  82 <= st <= 87 ->
  evt psegs (rk_bad_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateResetKeep) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST NOK STR RNG.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  carve_frame 32%nat ST.
  zstep. zstep. br_f B0. try clear B0.
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  do 5 zstep.
  zstep. zstep. br_f B4. try clear B4.
  zstep. zstep. br_f B6. try clear B6.
  zstep. rewrite (sx32_small st) by lia.
  assert (N42 : st <> 42) by (intros ->; apply NOK; dst_in).
  assert (N666 : st <> 666) by (intros ->; apply NOK; dst_in).
  zstep. zstep. zstep.
  destruct (Z_le_dec 57 st) as [L57|L57]; [destruct (Z_le_dec st 113) as [H113|H113]|].
  - br_f B7. try clear B7.
    assert (HIN : In st (map (fun k => 82 + Z.of_nat k) (seq 0 6)))
      by (apply in_map_iff; exists (Z.to_nat (st - 82)); split; [lia|]; apply in_seq; lia).
    vm_compute in HIN.
    repeat destruct HIN as [<-|HIN]; try contradiction; try (exfalso; apply NOK; dst_in).
    1-3: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; zstep; rk_ret_bad FR ST (bv_unsigned sp).
    all: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; zstep; rk_ret_bad FR ST (bv_unsigned sp).
  - exfalso; clear - H113 RNG; lia.
  - exfalso; clear - L57 RNG; lia.
Qed.

Lemma rk_bad_p6 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv s st : Z) (za zf : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 32 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  88 <= st <= 93 ->
  evt psegs (rk_bad_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateResetKeep) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST NOK STR RNG.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  carve_frame 32%nat ST.
  zstep. zstep. br_f B0. try clear B0.
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  do 5 zstep.
  zstep. zstep. br_f B4. try clear B4.
  zstep. zstep. br_f B6. try clear B6.
  zstep. rewrite (sx32_small st) by lia.
  assert (N42 : st <> 42) by (intros ->; apply NOK; dst_in).
  assert (N666 : st <> 666) by (intros ->; apply NOK; dst_in).
  zstep. zstep. zstep.
  destruct (Z_le_dec 57 st) as [L57|L57]; [destruct (Z_le_dec st 113) as [H113|H113]|].
  - br_f B7. try clear B7.
    assert (HIN : In st (map (fun k => 88 + Z.of_nat k) (seq 0 6)))
      by (apply in_map_iff; exists (Z.to_nat (st - 88)); split; [lia|]; apply in_seq; lia).
    vm_compute in HIN.
    repeat destruct HIN as [<-|HIN]; try contradiction; try (exfalso; apply NOK; dst_in).
    1-3: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; zstep; rk_ret_bad FR ST (bv_unsigned sp).
    all: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; zstep; rk_ret_bad FR ST (bv_unsigned sp).
  - exfalso; clear - H113 RNG; lia.
  - exfalso; clear - L57 RNG; lia.
Qed.

Lemma rk_bad_p7 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv s st : Z) (za zf : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 32 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  94 <= st <= 99 ->
  evt psegs (rk_bad_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateResetKeep) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST NOK STR RNG.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  carve_frame 32%nat ST.
  zstep. zstep. br_f B0. try clear B0.
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  do 5 zstep.
  zstep. zstep. br_f B4. try clear B4.
  zstep. zstep. br_f B6. try clear B6.
  zstep. rewrite (sx32_small st) by lia.
  assert (N42 : st <> 42) by (intros ->; apply NOK; dst_in).
  assert (N666 : st <> 666) by (intros ->; apply NOK; dst_in).
  zstep. zstep. zstep.
  destruct (Z_le_dec 57 st) as [L57|L57]; [destruct (Z_le_dec st 113) as [H113|H113]|].
  - br_f B7. try clear B7.
    assert (HIN : In st (map (fun k => 94 + Z.of_nat k) (seq 0 6)))
      by (apply in_map_iff; exists (Z.to_nat (st - 94)); split; [lia|]; apply in_seq; lia).
    vm_compute in HIN.
    repeat destruct HIN as [<-|HIN]; try contradiction; try (exfalso; apply NOK; dst_in).
    1-3: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; zstep; rk_ret_bad FR ST (bv_unsigned sp).
    all: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; zstep; rk_ret_bad FR ST (bv_unsigned sp).
  - exfalso; clear - H113 RNG; lia.
  - exfalso; clear - L57 RNG; lia.
Qed.

Lemma rk_bad_p8 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv s st : Z) (za zf : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 32 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  100 <= st <= 105 ->
  evt psegs (rk_bad_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateResetKeep) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST NOK STR RNG.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  carve_frame 32%nat ST.
  zstep. zstep. br_f B0. try clear B0.
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  do 5 zstep.
  zstep. zstep. br_f B4. try clear B4.
  zstep. zstep. br_f B6. try clear B6.
  zstep. rewrite (sx32_small st) by lia.
  assert (N42 : st <> 42) by (intros ->; apply NOK; dst_in).
  assert (N666 : st <> 666) by (intros ->; apply NOK; dst_in).
  zstep. zstep. zstep.
  destruct (Z_le_dec 57 st) as [L57|L57]; [destruct (Z_le_dec st 113) as [H113|H113]|].
  - br_f B7. try clear B7.
    assert (HIN : In st (map (fun k => 100 + Z.of_nat k) (seq 0 6)))
      by (apply in_map_iff; exists (Z.to_nat (st - 100)); split; [lia|]; apply in_seq; lia).
    vm_compute in HIN.
    repeat destruct HIN as [<-|HIN]; try contradiction; try (exfalso; apply NOK; dst_in).
    1-3: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; zstep; rk_ret_bad FR ST (bv_unsigned sp).
    all: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; zstep; rk_ret_bad FR ST (bv_unsigned sp).
  - exfalso; clear - H113 RNG; lia.
  - exfalso; clear - L57 RNG; lia.
Qed.

Lemma rk_bad_p9 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv s st : Z) (za zf : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 32 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  106 <= st <= 109 ->
  evt psegs (rk_bad_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateResetKeep) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST NOK STR RNG.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  carve_frame 32%nat ST.
  zstep. zstep. br_f B0. try clear B0.
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  do 5 zstep.
  zstep. zstep. br_f B4. try clear B4.
  zstep. zstep. br_f B6. try clear B6.
  zstep. rewrite (sx32_small st) by lia.
  assert (N42 : st <> 42) by (intros ->; apply NOK; dst_in).
  assert (N666 : st <> 666) by (intros ->; apply NOK; dst_in).
  zstep. zstep. zstep.
  destruct (Z_le_dec 57 st) as [L57|L57]; [destruct (Z_le_dec st 113) as [H113|H113]|].
  - br_f B7. try clear B7.
    assert (HIN : In st (map (fun k => 106 + Z.of_nat k) (seq 0 4)))
      by (apply in_map_iff; exists (Z.to_nat (st - 106)); split; [lia|]; apply in_seq; lia).
    vm_compute in HIN.
    repeat destruct HIN as [<-|HIN]; try contradiction; try (exfalso; apply NOK; dst_in).
    1-3: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; zstep; rk_ret_bad FR ST (bv_unsigned sp).
    all: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; zstep; rk_ret_bad FR ST (bv_unsigned sp).
  - exfalso; clear - H113 RNG; lia.
  - exfalso; clear - L57 RNG; lia.
Qed.

Lemma rk_bad_p10 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv s st : Z) (za zf : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 32 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  110 <= st <= 113 ->
  evt psegs (rk_bad_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateResetKeep) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST NOK STR RNG.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  carve_frame 32%nat ST.
  zstep. zstep. br_f B0. try clear B0.
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  do 5 zstep.
  zstep. zstep. br_f B4. try clear B4.
  zstep. zstep. br_f B6. try clear B6.
  zstep. rewrite (sx32_small st) by lia.
  assert (N42 : st <> 42) by (intros ->; apply NOK; dst_in).
  assert (N666 : st <> 666) by (intros ->; apply NOK; dst_in).
  zstep. zstep. zstep.
  destruct (Z_le_dec 57 st) as [L57|L57]; [destruct (Z_le_dec st 113) as [H113|H113]|].
  - br_f B7. try clear B7.
    assert (HIN : In st (map (fun k => 110 + Z.of_nat k) (seq 0 4)))
      by (apply in_map_iff; exists (Z.to_nat (st - 110)); split; [lia|]; apply in_seq; lia).
    vm_compute in HIN.
    repeat destruct HIN as [<-|HIN]; try contradiction; try (exfalso; apply NOK; dst_in).
    all: zstep; zstep; zstep; zstep; zstep; br_t B8; try clear B8; zstep; zstep; br_f B9; try clear B9; zstep; zstep; br_f B10; try clear B10; zstep; rk_ret_bad FR ST (bv_unsigned sp).
  - exfalso; clear - H113 RNG; lia.
  - exfalso; clear - L57 RNG; lia.
Qed.

Lemma rk_bad : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv s st : Z) (za zf : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 32 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  evt psegs (rk_bad_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateResetKeep) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST NOK STR.
  (*           (G08 speed, ENGINE-QED cut): the 11 status ranges, each its own part lemma *)
  assert (CS : (st < 57 \/ 113 < st) \/ (57 <= st <= 63) \/ (64 <= st <= 69) \/ (70 <= st <= 75) \/ (76 <= st <= 81) \/ (82 <= st <= 87) \/ (88 <= st <= 93) \/ (94 <= st <= 99) \/ (100 <= st <= 105) \/ (106 <= st <= 109) \/ (110 <= st <= 113)) by (clear - STR; lia).
  destruct CS as [C|[C|[C|[C|[C|[C|[C|[C|[C|[C|C]]]]]]]]]].
  - eapply rk_bad_p0; eassumption.
  - eapply rk_bad_p1; eassumption.
  - eapply rk_bad_p2; eassumption.
  - eapply rk_bad_p3; eassumption.
  - eapply rk_bad_p4; eassumption.
  - eapply rk_bad_p5; eassumption.
  - eapply rk_bad_p6; eassumption.
  - eapply rk_bad_p7; eassumption.
  - eapply rk_bad_p8; eassumption.
  - eapply rk_bad_p9; eassumption.
  - eapply rk_bad_p10; eassumption.
Qed.

(** the registers and the pc after the level test (1.4): s2 holds matches at level 0, 0 otherwise *)
Local Ltac rk_to_trinit K lv :=
  (* li s2,0 ; lw a1,level ; sd adler ; li a0,-2 ; sd gzhead ; sw last_flush ; bnez a1 *)
  zstep; zstep; rewrite (sx32_small lv) by lia; zstep; zstep; zstep; zstep; zstep;
  let L0 := fresh "L0" in let BL := fresh "BL" in
  destruct (Z.eq_dec lv 0) as [L0|L0];
  [ rewrite (proj2 (Z.eqb_eq lv 0) L0) in K; br_f BL; try clear BL;
    (* lui ; add ; lw s2,matches ; mv a0,s0 ; jal _tr_init *)
    zstep; zstep; zstep; zstep; zstep; eapply K; eassumption
  | rewrite (proj2 (Z.eqb_neq lv 0) L0) in K; br_t BL; try clear BL;
    zstep; zstep; eapply K; eassumption ].

(** + 0x60 on: the stores, the wrapper's sign, the status, the checksum call, gzhead, last_flush, the level-0 read of
    matches, and on to _tr_init's entry *)
Lemma rk_body : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo usp pv s wr lv mt : Z) (pbw j1 j2 j3 j4 j5 jst j6 j7 j8 jg : word),
  @CkStmtDP.ck_libDP (OP.mkFP F fc) ->
  mem_inv psegs m -> stk psegs m lo usp -> lo + 160 <= usp -> usp + 32 < 2^64 ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ usp + 32 <= pv) -> (s + 5968 <= lo \/ usp + 32 <= s) -> (pv + 112 <= s \/ s + 5968 <= pv) ->
  -2^31 < wr < 2^31 -> 0 <= lv < 2^31 ->
  ro_cells psegs m (s + AddrP.o_deflate_state__level) [C4 (Z_to_bv 64 lv)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__matches) [C4 (Z_to_bv 64 mt)] ->
  rw_cells psegs m (s + AddrP.o_deflate_state__gzhead) [C8 jg] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__pending_buf) [C8 pbw] ->
  rw_cells psegs m (pv + AddrP.o_z_stream__total_in) [C8 j1] ->
  rw_cells psegs m (pv + AddrP.o_z_stream__total_out) [C8 j2] ->
  rw_cells psegs m (pv + AddrP.o_z_stream__msg) [C8 j3] ->
  rw_cells psegs m (pv + AddrP.o_z_stream__data_type) [C4 j4] ->
  rw_cells psegs m (pv + AddrP.o_z_stream__adler) [C8 j5] ->
  rw_cells psegs m (s + AddrP.o_deflate_state__status) [C4 jst] ->
  rw_cells psegs m (s + AddrP.o_deflate_state__pending_out) [C8 j6] ->
  rw_cells psegs m (s + AddrP.o_deflate_state__pending) [C8 j7] ->
  rw_cells psegs m (s + AddrP.o_deflate_state__wrap) [C4 (Z_to_bv 64 wr)] ->
  rw_cells psegs m (s + AddrP.o_deflate_state__last_flush) [C4 j8] ->
  (forall (m1 : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
     mem_inv psegs m1 -> stk psegs m1 lo usp ->
     munch [(lo, usp); (pv + 16, pv + 24); (pv + 40, pv + 56); (pv + 88, pv + 92); (pv + 96, pv + 104);
            (s + 8, s + 12); (s + 32, s + 64); (s + 76, s + 80)] m m1 -> wmono psegs m m1 ->
     rw_cells psegs m1 (pv + AddrP.o_z_stream__total_in) [C8 (Z_to_bv 64 0)] ->
     rw_cells psegs m1 (pv + AddrP.o_z_stream__total_out) [C8 (Z_to_bv 64 0)] ->
     rw_cells psegs m1 (pv + AddrP.o_z_stream__msg) [C8 (Z_to_bv 64 0)] ->
     rw_cells psegs m1 (pv + AddrP.o_z_stream__data_type) [C4 (Z_to_bv 64 2)] ->
     rw_cells psegs m1 (pv + AddrP.o_z_stream__adler) [C8 (Z_to_bv 64 (if rk_wrap wr =? 2 then 0 else 1))] ->
     rw_cells psegs m1 (s + AddrP.o_deflate_state__status) [C4 (Z_to_bv 64 (if rk_wrap wr =? 2 then 57 else 42))] ->
     rw_cells psegs m1 (s + AddrP.o_deflate_state__pending_out) [C8 pbw] ->
     rw_cells psegs m1 (s + AddrP.o_deflate_state__pending) [C8 (Z_to_bv 64 0)] ->
     rw_cells psegs m1 (s + AddrP.o_deflate_state__wrap) [C4 (Z_to_bv 64 (rk_wrap wr))] ->
     rw_cells psegs m1 (s + AddrP.o_deflate_state__last_flush) [C4 (Z_to_bv 64 (-2))] ->
     rw_cells psegs m1 (s + AddrP.o_deflate_state__gzhead) [C8 (Z_to_bv 64 0)] ->
     evt psegs Q
       (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_deflateResetKeep + 0x108))) (Z_to_bv 64 usp) gp tp t0' t1' t2' (Z_to_bv 64 s) (Z_to_bv 64 pv)
                (Z_to_bv 64 s) a1' a2' a3' a4' a5' a6' a7'
                (if lv =? 0 then sx32 (Z_to_bv 64 mt) else Z_to_bv 64 0) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F (Z_to_bv 64 AddrP.f__tr_init) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 (Z_to_bv 64 s) s1 (Z_to_bv 64 pv) (Z_to_bv 64 (-2)) a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateResetKeep + 0x60))) fc None m (seg_rom psegs)).
Proof.
  intros until jg. intros CK MI ST LOU U64 PVR PVH PV8 SR SH S8 PVS SS PSA WRR LVR HLV HMT HGZ PB H1 H2 H3 H4 H5 HST H6 H7 HW H8 K.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(lo, usp); (pv + 16, pv + 24); (pv + 40, pv + 56); (pv + 88, pv + 92); (pv + 96, pv + 104);
                          (s + 8, s + 12); (s + 32, s + 64); (s + 76, s + 80)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  (* li a1,2 ; sd total_out ; sd msg ; ld pending_buf ; lw wrap ; sd total_in ; sw data_type ; sd pending_out ; sd pending *)
  do 4 zstep. zstep. rewrite (sx32_small wr) by lia.
  do 4 zstep.
  destruct (Z_lt_le_dec wr 0) as [WN|WP].
  - (* bgez not taken ; negw ; sw wrap *)
    zstep.
    assert (U : bv_unsigned (Z_to_bv 64 wr) = wr + 2^64).
    { rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
      symmetry. apply (Z.mod_unique wr (2^64) (-1) (wr + 2^64)); lia. }
    rewrite bv_lts_zero_r, U. replace (2^63 <=? wr + 2^64) with true by (symmetry; apply Z.leb_le; lia). cbn [negb].
    zstep. rewrite ?land_neg64 by lia. rewrite ?swrap_negw by lia.
    zstep.
    assert (RW : rk_wrap wr = - wr) by (unfold rk_wrap; rewrite (proj2 (Z.ltb_lt wr 0) WN); reflexivity).
    rewrite RW in K.
    (* beq a2,a1: a gzip stream *)
    zstep. destruct (Z.eq_dec (- wr) 2) as [G2|G2].
    + rewrite (proj2 (Z.eqb_eq (- wr) 2) G2) in K.
      br_t B11. try clear B11.
      zstep. zstep. zstep. zstep. zstep. br_f B12. try clear B12.
      zstep. zstep. zstep.
      call (crc32_null_evtG F fc CK _ usp lo); [exact ST | lia | lia | assumption | reflexivity |].
      rk_to_trinit K lv.
    + rewrite (proj2 (Z.eqb_neq (- wr) 2) G2) in K.
      br_f B11. try clear B11.
      zstep. zstep. zstep. zstep. zstep. br_f B12. try clear B12.
      zstep. zstep. zstep.
      call (adler32_null_evtG F fc CK _ usp lo); [exact ST | lia | lia | assumption | reflexivity |].
      zstep.   (* j + 0xd8 *)
      rk_to_trinit K lv.
  - zstep.
    rewrite bv_lts_zero_r, unsigned_lit by lia. replace (2^63 <=? wr) with false by (symmetry; apply Z.leb_gt; lia). cbn [negb].
    assert (RW : rk_wrap wr = wr) by (unfold rk_wrap; rewrite (proj2 (Z.ltb_ge wr 0) WP); reflexivity).
    rewrite RW in K.
    zstep. destruct (Z.eq_dec wr 2) as [G2|G2].
    + rewrite (proj2 (Z.eqb_eq wr 2) G2) in K.
      br_t B11. try clear B11.
      zstep. zstep. zstep. zstep. zstep. br_f B12. try clear B12.
      zstep. zstep. zstep.
      call (crc32_null_evtG F fc CK _ usp lo); [exact ST | lia | lia | assumption | reflexivity |].
      rk_to_trinit K lv.
    + rewrite (proj2 (Z.eqb_neq wr 2) G2) in K.
      br_f B11. try clear B11.
      zstep. zstep. zstep. zstep. zstep. br_f B12. try clear B12.
      zstep. zstep. zstep.
      call (adler32_null_evtG F fc CK _ usp lo); [exact ST | lia | lia | assumption | reflexivity |].
      zstep.   (* j + 0xd8 *)
      rk_to_trinit K lv.
Qed.

(** + 0x108, back from _tr_init (1.4): matches := s2 ; block_start := strstart ; match_length := 2 ;
    match_available := 0 ; lookahead := 0 ; prev_length := 2 ; then the frame back, a0 := a1 = 0, ret *)
Definition rk_tail_post (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo s ss : Z) (mv : word) (m : mem) (ms' : machine_state) : Prop :=
  exists (a1' a2' : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(s + 152, s + 164); (s + 168, s + 172); (s + 180, s + 188); (s + 5928, s + 5932)] m m'
    /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp)
    /\ rw_cells psegs m' (s + AddrP.o_deflate_state__matches) [C4 mv]
    /\ rw_cells psegs m' (s + AddrP.o_deflate_state__block_start) [C8 (Z_to_bv 64 ss)]
    /\ rw_cells psegs m' (s + AddrP.o_deflate_state__match_length) [C4 (Z_to_bv 64 2)]
    /\ rw_cells psegs m' (s + AddrP.o_deflate_state__match_available) [C4 (Z_to_bv 64 0)]
    /\ rw_cells psegs m' (s + AddrP.o_deflate_state__lookahead) [C4 (Z_to_bv 64 0)]
    /\ rw_cells psegs m' (s + AddrP.o_deflate_state__prev_length) [C4 (Z_to_bv 64 2)].

Lemma rk_tail : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra' s1' a0 : word)
    (lo s ss : Z) (mv jm jb j1 j2 j3 j4 : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -32) -> lo + 32 <= bv_unsigned sp ->
  0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  0 <= ss < 2^31 ->
  rw_cells psegs m (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__strstart) [C4 (Z_to_bv 64 ss)] ->
  rw_cells psegs m (s + AddrP.o_deflate_state__matches) [C4 jm] ->
  rw_cells psegs m (s + AddrP.o_deflate_state__block_start) [C8 jb] ->
  rw_cells psegs m (s + AddrP.o_deflate_state__match_length) [C4 j1] ->
  rw_cells psegs m (s + AddrP.o_deflate_state__match_available) [C4 j2] ->
  rw_cells psegs m (s + AddrP.o_deflate_state__lookahead) [C4 j3] ->
  rw_cells psegs m (s + AddrP.o_deflate_state__prev_length) [C4 j4] ->
  evt psegs (rk_tail_post F fc ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo s ss mv m)
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 (Z_to_bv 64 s) s1' a0 a1 a2 a3 a4 a5 a6 a7 mv s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateResetKeep + 0x108))) fc None m (seg_rom psegs)).
Proof.
  intros until j4. intros MI ST LOSP SR SH S8 SS SSR FR HSS HM HB H1 H2 H3 H4. pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(s + 152, s + 164); (s + 168, s + 172); (s + 180, s + 188); (s + 5928, s + 5932)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  (* li a1,0 ; lui a0,1 ; lwu a2,strstart *)
  zstep. zstep. zstep.
  replace (zx32 (Z_to_bv 64 ss)) with (Z_to_bv 64 ss)
    by (unfold zx32; rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus; change (2 ^ Z.of_N 64) with (2^64);
        rewrite (Z.mod_small ss (2^64)) by lia; rewrite (Z.mod_small ss (2^32)) by lia; reflexivity).
  (* add a0,s0,a0 ; sw s2,matches ; li a0,2 ; sd a2,block_start ; sw match_length ; sw match_available ;
     sw lookahead ; sw prev_length *)
  do 8 zstep.
  (* ld ra ; ld s0 ; ld s1 ; ld s2 ; addi sp ; mv a0,a1 ; ret *)
  do 7 zstep.
  apply evt_done. unfold rk_tail_post. do 3 eexists.
  split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
  split; [release_frame FR ST (bv_unsigned sp); exact ST|].
  split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; eassumption.
Qed.
