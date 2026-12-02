(*              (Part D A-lib,           ): raw walks of deflateReset on the {02, 13, 14} UBSan image, in ZdResetRawU's
   style. deflateReset has a 32-byte frame (ra, s0, s1), calls deflateResetKeep (left to the caller: ZdResetU's
   deflateResetKeep_gen), and on Z_OK runs lm_init inline: window_size, CLEAR_HASH (head[hash_size - 1] = 0 and a
   memset of the rest), the configuration_table row of the level, and the match state. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.   (* the build's address table: qualified names only, never Import *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (* addr! : compound table addresses *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require F_memset.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateLz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdRawU ZdSmallRawU ZdResetRawU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

(** the walker's forms of 2 * (hash_size - 1) (slli 32 ; srli 31) and of 2 * w_size (lwu ; slli 1) *)
Lemma lsl32_srl31 : forall h, 1 <= h < 2^31 -> Z.land ((h + -1) ≪ 32) 18446744073709551615 ≫ 31 = 2 * (h - 1).
Proof.
  intros h Hh. rewrite Z.shiftl_mul_pow2 by lia. change 18446744073709551615 with (Z.ones 64).
  rewrite Z.land_ones by lia. rewrite Z.mod_small by lia. rewrite Z.shiftr_div_pow2 by lia.
  change (2 ^ 32) with (2 * 2 ^ 31). rewrite Z.mul_assoc. rewrite Z.div_mul by lia. lia.
Qed.

Lemma zx32_dbl : forall w, 0 <= w < 2^32 -> bv_unsigned (zx32 (Z_to_bv 64 w)) ≪ 1 = 2 * w.
Proof.
  intros w Hw. unfold zx32. rewrite (unsigned_lit w) by lia. rewrite (Z.mod_small w) by lia.
  rewrite (unsigned_lit w) by lia. rewrite Z.shiftl_mul_pow2 by lia. lia.
Qed.

(* ===================================================================== *)
(** ** the entry: the frame, then the call of deflateResetKeep *)
(* zlib 1.4 (                 ; STATEMENT CHANGES on 1.4 code facts, UBSan ELF fill_window+0x208 .. fill_window+0x344,
                                    ; the model row is Api14.deflateReset14 / lm_init14): the frame holds s2; rc waits
   in s2 and s1 = &s->matches across the memset; after it the code also stores matches := 0 and slid := 0 (the 4
   bytes at s + 5960, a field the model does not carry yet: dr_lm2 takes and returns that cell as a premise). *)

Lemma dr_entry : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (lo pv : Z),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 32 <= bv_unsigned sp ->
  (* zlib 1.4 (                 ; STATEMENT CHANGES on code facts, 1.4 UBSan ELF fill_window+0x208 ..): the frame saves s2 too
     (`sd s2,0(sp)`: no free slot), so the continuation's frame is [C8 s2; C8 s1; C8 s0; C8 ra] *)
  (forall (m0 : mem),
     mem_inv psegs m0 -> stk psegs m0 lo (bv_unsigned sp + -32) ->
     rw_cells psegs m0 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra] ->
     munch [(bv_unsigned sp + -32, bv_unsigned sp)] m m0 -> wmono psegs m m0 ->
     evt psegs Q
       (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_deflateReset + 0x1c))) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2
                (Z_to_bv 64 pv) s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrU.f_deflateResetKeep) fc None m0 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrU.f_deflateReset) fc None m (seg_rom psegs)).
Proof.
  intros until pv. intros MI ST LOSP K.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  carve_frame 32%nat ST.
  (* addi sp ; sd ra ; sd s0 ; sd s1 ; sd s2 ; mv s0,a0 ; jal deflateResetKeep *)
  do 7 zstep.
  eapply K; eassumption.
Qed.

(** back from deflateResetKeep with rc <> 0: the epilogue returns it *)
Lemma dr_ret_bad : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra' s0' s1' : word)
    (lo rc : Z),
  stk psegs m lo (bv_unsigned sp + -32) -> lo + 32 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra] -> -2^31 <= rc < 2^31 -> rc <> 0 ->
  evt psegs (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 rc) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                 F (ret_pc ra) fc None m (seg_rom psegs) /\ stk psegs m lo (bv_unsigned sp))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 s0' s1' (Z_to_bv 64 rc) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateReset + 0x1c))) fc None m (seg_rom psegs)).
Proof.
  intros until rc. intros ST LOSP FR RCR RC0. pose proof (proj1 ST) as LO0.
  zstep. rewrite (bv_eqb_neq _ _ (lit_neq rc 0 ltac:(lia) ltac:(lia) RC0)). cbv beta iota.
  (* ld ra ; ld s0 ; ld s1 ; ld s2 ; addi sp ; ret *)
  zstep. zstep. zstep. zstep. zstep. zstep.
  apply evt_done. split; [reflexivity|].
  release_frame FR ST (bv_unsigned sp). exact ST.
Qed.

(* ===================================================================== *)
(** ** lm_init, inline after rc = Z_OK: up to the memset of head *)

(** + 0x18 with rc = 0: the UBSan re-checks of strm / s, window_size = 2 * w_size, head[hash_size - 1] = 0 (with the
    pointer-overflow and alignment checks), and on to memset(head, 0, 2 * (hash_size - 1)) *)
Lemma dr_lm1 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra' : word)
    (usp pv s ws hs ph : Z) (jws jlast : word),
  mem_inv psegs m ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  0 <= ws < 2^31 -> 1 <= hs < 2^31 -> 0 < ph -> ph mod 2 = 0 -> ph + 2 * hs <= 2^64 ->
  (s + 5968 <= ph \/ ph + 2 * hs <= s) ->
  ro_cells psegs m (pv + AddrU.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrU.o_deflate_state__w_size) [C4 (Z_to_bv 64 ws)] ->
  ro_cells psegs m (s + AddrU.o_deflate_state__hash_size) [C4 (Z_to_bv 64 hs)] ->
  ro_cells psegs m (s + AddrU.o_deflate_state__head) [C8 (Z_to_bv 64 ph)] ->
  rw_cells psegs m (s + AddrU.o_deflate_state__window_size) [C8 jws] ->
  rw_cells psegs m (ph + 2 * (hs - 1)) [C2 jlast] ->
  (forall (m1 : mem) (a3' a4' a5' : word),
     mem_inv psegs m1 -> munch [(s + 104, s + 112); (ph + 2 * (hs - 1), ph + 2 * hs)] m m1 -> wmono psegs m m1 ->
     rw_cells psegs m1 (s + AddrU.o_deflate_state__window_size) [C8 (Z_to_bv 64 (2 * ws))] ->
     rw_cells psegs m1 (ph + 2 * (hs - 1)) [C2 (Z_to_bv 64 0)] ->
     evt psegs Q
       (* zlib 1.4: rc waits in s2 (1.3.1: s1) and s1 = &s->matches (`lui ; addw s1,a0,1832 ; add s1,s0,s1`) for the
          three stores after the memset (matches, slid, insert) *)
       (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_deflateReset + 0xb8))) (Z_to_bv 64 usp) gp tp t0 t1 t2 (Z_to_bv 64 s)
                (Z_to_bv 64 (s + 5928)) (Z_to_bv 64 ph) (Z_to_bv 64 0) (Z_to_bv 64 (2 * (hs - 1))) a3' a4' a5' a6 a7
                (Z_to_bv 64 0) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrU.f_memset) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra' (Z_to_bv 64 usp) gp tp t0 t1 t2 (Z_to_bv 64 pv) s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateReset + 0x1c))) fc None m (seg_rom psegs)).
Proof.
  intros until jlast. intros MI PVR PVH PV8 SR SH S8 WSR HSR PH0 PH2 PHH PHS SC CWS CHS CHD HWS HLAST K.
  pose proof (munch_refl [(s + 104, s + 112); (ph + 2 * (hs - 1), ph + 2 * hs)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* beqz a0 (taken: rc = 0) ; beqz strm ; andi ; bnez ; ld state ; beqz ; andi ; bnez *)
  zstep. br_t B0. try clear B0.
  zstep. br_f B1. try clear B1.
  zstep. zstep. br_f_by B2 ltac:(apply B2; apply land7_mod8; lia). try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  zstep. zstep. br_f_by B4 ltac:(apply B4; apply land7_mod8; lia). try clear B4.
  (* lwu w_size ; lw hash_size ; ld head ; slli ; addi ; slli ; srli ; add ; sd window_size *)
  zstep. zstep. rewrite (sx32_small hs) by lia. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite (lsl32_srl31 hs) in * by lia. rewrite (zx32_dbl ws) in * by lia.
  (* bltu (no wrap) ; snez ; seqz ; xor ; beqz (the p + i guard) *)
  zstep. br_f B5. try clear B5.
  zstep. zstep. zstep. zstep. rewrite (ptr_guard_xor ph (ph + 2 * (hs - 1))) by lia. br_f B6. try clear B6.
  (* beqz head ; andi ; bnez (alignment) *)
  zstep. br_f B7. try clear B7.
  zstep. zstep. br_f_by B8 ltac:(apply B8; change 1 with (Z.ones 1); rewrite Z.land_ones by lia; change (2 ^ 1) with 2;
                                Z.div_mod_to_equations; lia). try clear B8.
  (* mv s2,a0 ; lui a0,1 ; addw s1,a0,1832 ; add s1,s0,s1 ; sh zero,0(a3) ; mv a0,a1 ; li a1,0 ; jal memset *)
  (* the store address as one atom (the step engine splits a sum at its last +) *)
  remember (ph + 2 * (hs - 1)) as ha eqn:Eha in *.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  subst ha.
  eapply K; eassumption.
Qed.

(* ===================================================================== *)
(** ** lm_init after the memset: the configuration_table row of the level, the match state, the return *)

(** zmodel's row (good, lazy, nice, chain), by component *)
Definition cfg_good (l : Z) : Z := fst (fst (fst (DeflateLz.configuration_table l))).
Definition cfg_lazy (l : Z) : Z := snd (fst (fst (DeflateLz.configuration_table l))).
Definition cfg_nice (l : Z) : Z := snd (fst (DeflateLz.configuration_table l)).
Definition cfg_chain (l : Z) : Z := snd (DeflateLz.configuration_table l).

(** deflate.c's configuration_table as the image holds it (.data.rel.ro: read through the overlay, so the walk needs
    these cells; the callers get them from urelro_cells0 with U_zmisc.ro_CB_pristine) *)
(*             speed: the match annotated `return list byte` (elaborated term identical to the unannotated text,
   constr_eq-checked in a      ); unannotated, elaborating it against the ascription took 2.1-2.4 s u *)
Definition cfg_tab_bytes : list byte :=
  match image_bytes psegs AddrU.d_configuration_table 160 return list byte with Some b => b | None => [] end.

(** the post: back at ra with a0 = Z_OK, the frame released, the eleven stores *)
Definition dr_lm2_post (F : bvmap 5 word) (fc : bv 32) (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo s lv : Z) (m : mem) (ms' : machine_state) : Prop :=
  exists (a1' a2' a3' a4' a5' a6' a7' : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(s + 128, s + 132); (s + 152, s + 156); (s + 152, s + 164); (s + 168, s + 176); (s + 180, s + 196);
              (s + 204, s + 212); (s + 5928, s + 5936); (s + 5960, s + 5964)] m m'
    /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp)
    (* zlib 1.4: matches := 0 and slid := 0 (`sw zero,0(s1)`, `sw zero,32(s1)` with s1 = s + 5928) *)
    /\ rw_cells psegs m' (s + AddrU.o_deflate_state__matches) [C4 (Z_to_bv 64 0)]
    /\ rw_cells psegs m' (s + 5960) [C4 (Z_to_bv 64 0)]
    /\ rw_cells psegs m' (s + AddrU.o_deflate_state__insert) [C4 (Z_to_bv 64 0)]
    /\ rw_cells psegs m' (s + AddrU.o_deflate_state__lookahead) [C4 (Z_to_bv 64 0)]
    /\ rw_cells psegs m' (s + AddrU.o_deflate_state__prev_length) [C4 (Z_to_bv 64 2)]
    /\ rw_cells psegs m' (s + AddrU.o_deflate_state__max_chain_length) [C4 (Z_to_bv 64 (cfg_chain lv))]
    /\ rw_cells psegs m' (s + AddrU.o_deflate_state__max_lazy_match) [C4 (Z_to_bv 64 (cfg_lazy lv))]
    /\ rw_cells psegs m' (s + AddrU.o_deflate_state__good_match) [C4 (Z_to_bv 64 (cfg_good lv))]
    /\ rw_cells psegs m' (s + AddrU.o_deflate_state__nice_match) [C4 (Z_to_bv 64 (cfg_nice lv))]
    /\ rw_cells psegs m' (s + AddrU.o_deflate_state__ins_h) [C4 (Z_to_bv 64 0)]
    /\ rw_cells psegs m' (s + AddrU.o_deflate_state__block_start) [C8 (Z_to_bv 64 0)]
    /\ rw_cells psegs m' (s + AddrU.o_deflate_state__match_length) [C4 (Z_to_bv 64 2)]
    /\ rw_cells psegs m' (s + AddrU.o_deflate_state__match_available) [C8 (Z_to_bv 64 0)].

(*             speed (    , G09): dr_lm2 walked the same 30 instructions once per level (z15: 183.6 s u, Qed
   32.6 s). Now one walk generic in the level over the row's four C2 cells at table + 16 * level (dr_lm2_row), and
   dr_lm2 instantiates it with the row cut from the 160-byte table block (ro_CB_slice, cfg_row_ok). *)
(** dr_lm2's post with the row's four values as parameters (dr_lm2_post lv is dr_lm2_postv (cfg_* lv)) *)
Definition dr_lm2_postv (F : bvmap 5 word) (fc : bv 32) (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo s gd lz nc ch : Z) (m : mem) (ms' : machine_state) : Prop :=
  exists (a1' a2' a3' a4' a5' a6' a7' : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(s + 128, s + 132); (s + 152, s + 156); (s + 152, s + 164); (s + 168, s + 176); (s + 180, s + 196);
              (s + 204, s + 212); (s + 5928, s + 5936); (s + 5960, s + 5964)] m m'
    /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp)
    /\ rw_cells psegs m' (s + AddrU.o_deflate_state__matches) [C4 (Z_to_bv 64 0)]
    /\ rw_cells psegs m' (s + 5960) [C4 (Z_to_bv 64 0)]
    /\ rw_cells psegs m' (s + AddrU.o_deflate_state__insert) [C4 (Z_to_bv 64 0)]
    /\ rw_cells psegs m' (s + AddrU.o_deflate_state__lookahead) [C4 (Z_to_bv 64 0)]
    /\ rw_cells psegs m' (s + AddrU.o_deflate_state__prev_length) [C4 (Z_to_bv 64 2)]
    /\ rw_cells psegs m' (s + AddrU.o_deflate_state__max_chain_length) [C4 (Z_to_bv 64 ch)]
    /\ rw_cells psegs m' (s + AddrU.o_deflate_state__max_lazy_match) [C4 (Z_to_bv 64 lz)]
    /\ rw_cells psegs m' (s + AddrU.o_deflate_state__good_match) [C4 (Z_to_bv 64 gd)]
    /\ rw_cells psegs m' (s + AddrU.o_deflate_state__nice_match) [C4 (Z_to_bv 64 nc)]
    /\ rw_cells psegs m' (s + AddrU.o_deflate_state__ins_h) [C4 (Z_to_bv 64 0)]
    /\ rw_cells psegs m' (s + AddrU.o_deflate_state__block_start) [C8 (Z_to_bv 64 0)]
    /\ rw_cells psegs m' (s + AddrU.o_deflate_state__match_length) [C4 (Z_to_bv 64 2)]
    /\ rw_cells psegs m' (s + AddrU.o_deflate_state__match_available) [C8 (Z_to_bv 64 0)].

(**             speed (one walk for the ten levels): lhu of a C2 cell loads zx16 of its word (Mem.zext_extract_le2) *)
Lemma zx16_small : forall z, 0 <= z < 2^16 -> zx16 (Z_to_bv 64 z) = Z_to_bv 64 z.
Proof.
  intros z Hz. unfold zx16. rewrite inr64_unsigned_lit by (unfold inr64; lia).
  rewrite Z.mod_small by lia. reflexivity.
Qed.

(** n bytes at offset k of a read-only byte block, as any cells with those bytes *)
Lemma ro_CB_slice : forall (m : mem) (T : Z) (n0 : nat) (B : list byte) (k n : nat) (cs : list cell),
  ro_cells psegs m T [CB n0 B] -> (k + n <= n0)%nat -> cells_wf cs ->
  cells_bytes cs = firstn n (skipn k B) ->
  ro_cells psegs m (T + Z.of_nat k) cs.
Proof.
  intros m T n0 B k n cs HT HK WF EQ.
  unfold ro_cells, cells_at in *. destruct HT as [HW HB]. split; [exact WF|].
  cbn [cells_wf cell_wf] in HW. destruct HW as [HL _].
  cbn [cells_bytes cbytes] in HB. rewrite app_nil_r in HB.
  rewrite <- (firstn_skipn k B) in HB. apply bytes_at_app in HB. destruct HB as [_ HB].
  rewrite length_firstn, Nat.min_l in HB by lia.
  rewrite <- (firstn_skipn n (skipn k B)) in HB. apply bytes_at_app in HB. destruct HB as [HB _].
  rewrite EQ. exact HB.
Qed.

(** the table's bytes, computed once; each row's four halfwords and their ranges *)
Definition cfg_tab_v : list byte := Eval vm_compute in cfg_tab_bytes.
Lemma cfg_tab_val : cfg_tab_bytes = cfg_tab_v.
Proof. vm_compute. reflexivity. Qed.

(** byte lists equal by their values (vm_compute leaves the bv well-formedness proofs of image bytes and computed
    bytes as different terms: printed alike, not unifiable) *)
Lemma bytes_eq_u : forall l1 l2 : list byte, map bv_unsigned l1 = map bv_unsigned l2 -> l1 = l2.
Proof.
  induction l1 as [|a l1 IH]; intros [|b l2] H; cbn in H; try discriminate; [reflexivity|].
  injection H as Hab Hl. f_equal; [apply bv_eq; exact Hab | exact (IH l2 Hl)].
Qed.

Lemma cfg_row_ok : forall lv, 0 <= lv <= 9 ->
  (0 <= cfg_good lv < 2^16 /\ 0 <= cfg_lazy lv < 2^16 /\ 0 <= cfg_nice lv < 2^16 /\ 0 <= cfg_chain lv < 2^16) /\
  cells_bytes [C2 (Z_to_bv 64 (cfg_good lv)); C2 (Z_to_bv 64 (cfg_lazy lv)); C2 (Z_to_bv 64 (cfg_nice lv));
               C2 (Z_to_bv 64 (cfg_chain lv))]
    = firstn 8 (skipn (Z.to_nat (16 * lv)) cfg_tab_v).
Proof.
  intros lv LV.
  assert (HIN : lv = 0 \/ lv = 1 \/ lv = 2 \/ lv = 3 \/ lv = 4 \/ lv = 5 \/ lv = 6 \/ lv = 7 \/ lv = 8 \/ lv = 9) by lia.
  destruct HIN as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]].
  all: split; [vm_compute; repeat split; try (intro X; discriminate X); try reflexivity
              | apply bytes_eq_u; vm_compute; reflexivity].
Qed.

Lemma dr_lm2_row : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo s lv gd lz nc ch : Z) (jmt jins jla jpl jmc jml jgd jnc jih jbs jmlen : word) (jsl jmas : list byte),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -32) -> lo + 32 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra] ->
  0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegs m (s + AddrU.o_deflate_state__level) [C4 (Z_to_bv 64 lv)] -> 0 <= lv <= 9 ->
  ro_cells psegs m (AddrU.d_configuration_table + 16 * lv)
    [C2 (Z_to_bv 64 gd); C2 (Z_to_bv 64 lz); C2 (Z_to_bv 64 nc); C2 (Z_to_bv 64 ch)] ->
  0 <= gd < 2^16 -> 0 <= lz < 2^16 -> 0 <= nc < 2^16 -> 0 <= ch < 2^16 ->
  (s + 5968 <= AddrU.d_configuration_table \/ AddrU.d_configuration_table + 160 <= s) ->
  rw_cells psegs m (s + AddrU.o_deflate_state__matches) [C4 jmt] ->
  rw_cells psegs m (s + 5960) [CB 4 jsl] ->
  rw_cells psegs m (s + AddrU.o_deflate_state__insert) [C4 jins] ->
  rw_cells psegs m (s + AddrU.o_deflate_state__lookahead) [C4 jla] ->
  rw_cells psegs m (s + AddrU.o_deflate_state__prev_length) [C4 jpl] ->
  rw_cells psegs m (s + AddrU.o_deflate_state__max_chain_length) [C4 jmc] ->
  rw_cells psegs m (s + AddrU.o_deflate_state__max_lazy_match) [C4 jml] ->
  rw_cells psegs m (s + AddrU.o_deflate_state__good_match) [C4 jgd] ->
  rw_cells psegs m (s + AddrU.o_deflate_state__nice_match) [C4 jnc] ->
  rw_cells psegs m (s + AddrU.o_deflate_state__ins_h) [C4 jih] ->
  rw_cells psegs m (s + AddrU.o_deflate_state__block_start) [C8 jbs] ->
  rw_cells psegs m (s + AddrU.o_deflate_state__match_length) [C4 jmlen] ->
  rw_cells psegs m (s + AddrU.o_deflate_state__match_available) [CB 8 jmas] ->
  evt psegs (dr_lm2_postv F fc ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo s gd lz nc ch m)
    (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_deflateReset + 0xb8))) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2
             (Z_to_bv 64 s) (Z_to_bv 64 (s + 5928)) a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 0) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateReset + 0xb8))) fc None m (seg_rom psegs)).
Proof.
  intros until jmas. intros MI ST LOSP FR SR SH S8 SS CLV LVR CROW GDR LZR NCR CHR TABS HMT HSL H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(s + 128, s + 132); (s + 152, s + 156); (s + 152, s + 164); (s + 168, s + 176); (s + 180, s + 196);
                          (s + 204, s + 212); (s + 5928, s + 5936); (s + 5960, s + 5964)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  (* lw level ; li 10 ; sw zero,matches ; sw zero,slid ; bgeu *)
  zstep. rewrite (sx32_small lv) by lia. zstep. zstep. zstep. zstep. br_f B0. try clear B0.
  (* slli ; auipc ; addi ; not ; bltu (the table + 16 * level guard) *)
  zstep. zstep. zstep. zstep. zstep.
  br_f_by B1 ltac:(clear - B1 LVR; rewrite Z.shiftl_mul_pow2 in B1 by lia;
                   change 18446744073709551615 with (Z.ones 64) in B1; rewrite Z.land_ones in B1 by lia;
                   rewrite Z.mod_small in B1 by lia; lia).
  try clear B1.
  (* mv a0,s2 ; add ; sw zero,insert *)
  zstep. zstep.
  replace (lv ≪ 4) with (16 * lv) in * by (rewrite Z.shiftl_mul_pow2 by lia; lia).
  zstep.
  (* the row's address as one atom: the step engine splits a sum at its last + (as dr_lm1) *)
  (* the table's address by its AddrU name (an only-parsing notation: the same literal in the goal;    , no decimal
     address in the text) *)
  rewrite ?(Z.add_comm (16 * lv) AddrU.d_configuration_table) in *.
  assert (RB0 : 0 <= AddrU.d_configuration_table + 16 * lv /\ AddrU.d_configuration_table + 16 * lv + 8 <= 2^64) by lia.
  set (rb := AddrU.d_configuration_table + 16 * lv) in *. clearbody rb.
  (* four lhu: each loads zx16 of its C2 word *)
  zstep.
  zstep. zstep. zstep.
  clear CROW.
  rewrite ?(zx16_small gd GDR), ?(zx16_small lz LZR), ?(zx16_small nc NCR), ?(zx16_small ch CHR).
  (* li 2 ; the ten other stores *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  (* ld ra ; ld s0 ; ld s1 ; ld s2 ; addi sp ; ret *)
  zstep. zstep. zstep. zstep. zstep. zstep.
  apply evt_done. unfold dr_lm2_postv. do 8 eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
  split; [release_frame FR ST (bv_unsigned sp); exact ST|].
  repeat (split; [eassumption|]). eassumption.
Qed.

Lemma dr_lm2 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo s lv : Z) (jmt jins jla jpl jmc jml jgd jnc jih jbs jmlen : word) (jsl jmas : list byte),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -32) -> lo + 32 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra] ->
  0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegs m (s + AddrU.o_deflate_state__level) [C4 (Z_to_bv 64 lv)] -> 0 <= lv <= 9 ->
  ro_cells psegs m AddrU.d_configuration_table [CB 160 cfg_tab_bytes] ->
  (* zlib 1.4: three stores into the struct (matches, slid, insert) come BEFORE the table reads, so the table's
     cells must survive them: the struct lies apart from the table *)
  (s + 5968 <= AddrU.d_configuration_table \/ AddrU.d_configuration_table + 160 <= s) ->
  rw_cells psegs m (s + AddrU.o_deflate_state__matches) [C4 jmt] ->
  (* slid: no field of the layout names these 4 bytes yet, so the caller has them as a byte block (ZdReset2U.junk_CB4) *)
  rw_cells psegs m (s + 5960) [CB 4 jsl] ->
  rw_cells psegs m (s + AddrU.o_deflate_state__insert) [C4 jins] ->
  rw_cells psegs m (s + AddrU.o_deflate_state__lookahead) [C4 jla] ->
  rw_cells psegs m (s + AddrU.o_deflate_state__prev_length) [C4 jpl] ->
  rw_cells psegs m (s + AddrU.o_deflate_state__max_chain_length) [C4 jmc] ->
  rw_cells psegs m (s + AddrU.o_deflate_state__max_lazy_match) [C4 jml] ->
  rw_cells psegs m (s + AddrU.o_deflate_state__good_match) [C4 jgd] ->
  rw_cells psegs m (s + AddrU.o_deflate_state__nice_match) [C4 jnc] ->
  rw_cells psegs m (s + AddrU.o_deflate_state__ins_h) [C4 jih] ->
  rw_cells psegs m (s + AddrU.o_deflate_state__block_start) [C8 jbs] ->
  rw_cells psegs m (s + AddrU.o_deflate_state__match_length) [C4 jmlen] ->
  rw_cells psegs m (s + AddrU.o_deflate_state__match_available) [CB 8 jmas] ->
  evt psegs (dr_lm2_post F fc ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo s lv m)
    (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_deflateReset + 0xb8))) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2
             (Z_to_bv 64 s) (Z_to_bv 64 (s + 5928)) a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 0) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateReset + 0xb8))) fc None m (seg_rom psegs)).
Proof.
  intros until jmas. intros MI ST LOSP FR SR SH S8 SS CLV LVR CTAB TABS HMT HSL H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11.
  (* one walk for all ten levels: the level's table row as four C2 cells cut from the table block *)
  rewrite cfg_tab_val in CTAB.
  destruct (cfg_row_ok lv LVR) as ((GDR & LZR & NCR & CHR) & ROW).
  pose proof (ro_CB_slice m AddrU.d_configuration_table 160 cfg_tab_v (Z.to_nat (16 * lv)) 8
                [C2 (Z_to_bv 64 (cfg_good lv)); C2 (Z_to_bv 64 (cfg_lazy lv)); C2 (Z_to_bv 64 (cfg_nice lv));
                 C2 (Z_to_bv 64 (cfg_chain lv))]
                CTAB ltac:(lia) ltac:(cbn [cells_wf cell_wf]; tauto) ROW) as CROW.
  rewrite Z2Nat.id in CROW by lia.
  exact (dr_lm2_row m F fc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           lo s lv (cfg_good lv) (cfg_lazy lv) (cfg_nice lv) (cfg_chain lv) jmt jins jla jpl jmc jml jgd jnc jih jbs jmlen jsl jmas
           MI ST LOSP FR SR SH S8 SS CLV LVR CROW GDR LZR NCR CHR TABS HMT HSL H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11).
Qed.
