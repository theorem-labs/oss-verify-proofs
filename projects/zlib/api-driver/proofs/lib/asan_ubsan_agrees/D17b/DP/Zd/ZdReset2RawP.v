(*         (Part D, ZD_P_SMALLS,           ): raw walks of deflateReset on the set-16 PLAIN image, the twin of
   DU/Zd/ZdReset2RawU (            's;                               ). The same 32-byte frame (ra, s0, s1) and call
   of deflateResetKeep (left to the caller); on Z_OK lm_init inline, with no UBSan re-checks or pointer guards and no
   level check: window_size, CLEAR_HASH (head[hash_size - 1] = 0 and a memset of the rest, return + 0x6c), the
   configuration_table row of the level (no branch), and the match state. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.   (* the P build's address table: qualified names only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (* addr! : compound table addresses *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require F_memset.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateLz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import ZdRawP ZdSmallRawP ZdResetRawP.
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
(* zlib 1.4 (                 ; STATEMENT CHANGES on 1.4 code facts, plain ELF crc32_combine_gen+0xb0 .. crc32_combine+0x78,
                              ; the model row is Api14.deflateReset14 / lm_init14): the frame holds s2 (no free slot);
   s2 = &s->matches (`lui ; addw 1832 ; add s2,s0,a2`) and rc waits in s1 across the memset; after it ONE 8-byte store
   `sd zero,0(s2)` clears matches and insert together and `sw zero,32(s2)` clears slid (the 4 bytes at s + 5960, no
   field of the layout yet: taken and returned as a byte block, as in DU/Zd/ZdReset2RawU). *)

Lemma dr_entry : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (lo pv : Z),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 32 <= bv_unsigned sp ->
  (forall (m0 : mem),
     mem_inv psegs m0 -> stk psegs m0 lo (bv_unsigned sp + -32) ->
     rw_cells psegs m0 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra] ->
     munch [(bv_unsigned sp + -32, bv_unsigned sp)] m m0 -> wmono psegs m m0 ->
     evt psegs Q
       (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_deflateReset + 0x1c))) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2
                (Z_to_bv 64 pv) s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrP.f_deflateResetKeep) fc None m0 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateReset) fc None m (seg_rom psegs)).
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
        F (Z_to_bv 64 (addr! (AddrP.f_deflateReset + 0x1c))) fc None m (seg_rom psegs)).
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

(** + 0x18 with rc = 0: window_size = 2 * w_size, head[hash_size - 1] = 0, and on to memset(head, 0, 2 * (hash_size - 1)) *)
Lemma dr_lm1 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra' : word)
    (usp pv s ws hs ph : Z) (jws jlast : word),
  mem_inv psegs m ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  0 <= ws < 2^31 -> 1 <= hs < 2^31 -> 0 < ph -> ph mod 2 = 0 -> ph + 2 * hs <= 2^64 ->
  (s + 5968 <= ph \/ ph + 2 * hs <= s) ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__w_size) [C4 (Z_to_bv 64 ws)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__hash_size) [C4 (Z_to_bv 64 hs)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__head) [C8 (Z_to_bv 64 ph)] ->
  rw_cells psegs m (s + AddrP.o_deflate_state__window_size) [C8 jws] ->
  rw_cells psegs m (ph + 2 * (hs - 1)) [C2 jlast] ->
  (forall (m1 : mem) (a3' a4' a5' : word),
     mem_inv psegs m1 -> munch [(s + 104, s + 112); (ph + 2 * (hs - 1), ph + 2 * hs)] m m1 -> wmono psegs m m1 ->
     rw_cells psegs m1 (s + AddrP.o_deflate_state__window_size) [C8 (Z_to_bv 64 (2 * ws))] ->
     rw_cells psegs m1 (ph + 2 * (hs - 1)) [C2 (Z_to_bv 64 0)] ->
     evt psegs Q
       (* zlib 1.4: s2 = &s->matches for the stores after the memset; rc waits in s1 *)
       (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_deflateReset + 0x80))) (Z_to_bv 64 usp) gp tp t0 t1 t2 (Z_to_bv 64 s)
                (Z_to_bv 64 0) (Z_to_bv 64 ph) (Z_to_bv 64 0) (Z_to_bv 64 (2 * (hs - 1))) a3' a4' a5' a6 a7
                (Z_to_bv 64 (s + 5928)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrP.f_memset) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra' (Z_to_bv 64 usp) gp tp t0 t1 t2 (Z_to_bv 64 pv) s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateReset + 0x1c))) fc None m (seg_rom psegs)).
Proof.
  intros until jlast. intros MI PVR PVH PV8 SR SH S8 WSR HSR PH0 PH2 PHH PHS SC CWS CHS CHD HWS HLAST K.
  pose proof (munch_refl [(s + 104, s + 112); (ph + 2 * (hs - 1), ph + 2 * hs)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* beqz a0 (taken: rc = 0) *)
  zstep. br_t B0. try clear B0.
  (* 1.4: ld s0 = state ; lui ; lwu w_size ; ld head ; lw hash_size ; addw ; add s2 ; slli ; addi ; sd window_size ;
     slli ; srli ; add *)
  do 5 zstep. rewrite (sx32_small hs) by lia. do 8 zstep.
  rewrite (lsl32_srl31 hs) in * by lia. rewrite (zx32_dbl ws) in * by lia.
  (* sh zero,0(a3) ; mv s1,a0 ; mv a0,a1 ; li a1,0 ; jal memset *)
  (* the store address as one atom (the step engine splits a sum at its last +) *)
  remember (ph + 2 * (hs - 1)) as ha eqn:Eha in *.
  zstep. zstep. zstep. zstep. zstep.
  subst ha. eapply K; eassumption.
Qed.

(* ===================================================================== *)
(** ** lm_init after the memset: the configuration_table row of the level, the match state, the return *)

(** zmodel's row (good, lazy, nice, chain), by component *)
Definition cfg_good (l : Z) : Z := fst (fst (fst (DeflateLz.configuration_table l))).
Definition cfg_lazy (l : Z) : Z := snd (fst (fst (DeflateLz.configuration_table l))).
Definition cfg_nice (l : Z) : Z := snd (fst (DeflateLz.configuration_table l)).
Definition cfg_chain (l : Z) : Z := snd (DeflateLz.configuration_table l).

(** deflate.c's configuration_table as the image holds it (.data.rel.ro: read through the overlay, so the walk needs
    these cells; the callers get them from prelro_cells0, as        's ZdParamsRawP.cfg_tab_bytesP) *)
Definition cfg_tab_bytes : list byte :=
  match image_bytes psegs AddrP.d_configuration_table 160 return list byte with Some b => b | None => [] end.
(*     (        ;            's finding on the U twin): the `return` annotation spares the elaborator's return-type
   inference (2.0-2.6 s); the elaborated term is IDENTICAL to the r2a text's (constr_eq      ) *)

(** the post: back at ra with a0 = Z_OK, the frame released, the eleven stores *)
Definition dr_lm2_post (F : bvmap 5 word) (fc : bv 32) (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo s lv : Z) (m : mem) (ms' : machine_state) : Prop :=
  exists (a1' a2' a3' a4' a5' a6' a7' : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(s + 128, s + 132); (s + 152, s + 156); (s + 152, s + 164); (s + 168, s + 176); (s + 180, s + 196);
              (s + 204, s + 212); (s + 5928, s + 5936); (s + 5960, s + 5964)] m m'
    /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp)
    (* zlib 1.4: matches and insert cleared by one 8-byte store at s + 5928; slid := 0 at s + 5960 *)
    /\ rw_cells psegs m' (s + 5928) [C8 (Z_to_bv 64 0)]
    /\ rw_cells psegs m' (s + 5960) [C4 (Z_to_bv 64 0)]
    /\ rw_cells psegs m' (s + AddrP.o_deflate_state__lookahead) [C4 (Z_to_bv 64 0)]
    /\ rw_cells psegs m' (s + AddrP.o_deflate_state__prev_length) [C4 (Z_to_bv 64 2)]
    /\ rw_cells psegs m' (s + AddrP.o_deflate_state__max_chain_length) [C4 (Z_to_bv 64 (cfg_chain lv))]
    /\ rw_cells psegs m' (s + AddrP.o_deflate_state__max_lazy_match) [C4 (Z_to_bv 64 (cfg_lazy lv))]
    /\ rw_cells psegs m' (s + AddrP.o_deflate_state__good_match) [C4 (Z_to_bv 64 (cfg_good lv))]
    /\ rw_cells psegs m' (s + AddrP.o_deflate_state__nice_match) [C4 (Z_to_bv 64 (cfg_nice lv))]
    /\ rw_cells psegs m' (s + AddrP.o_deflate_state__ins_h) [C4 (Z_to_bv 64 0)]
    /\ rw_cells psegs m' (s + AddrP.o_deflate_state__block_start) [C8 (Z_to_bv 64 0)]
    /\ rw_cells psegs m' (s + AddrP.o_deflate_state__match_length) [C4 (Z_to_bv 64 2)]
    /\ rw_cells psegs m' (s + AddrP.o_deflate_state__match_available) [C8 (Z_to_bv 64 0)].

(*     (        ,           ; proof-only): the configuration_table row of a SYMBOLIC level as four halfword cells, so
   dr_lm2 walks once instead of once per level (was: 10 walks of 27 steps, 164 s, + a 30 s Qed) *)
Lemma ro_cells_slice : forall m A bs k cs,
  ro_cells psegs m A [CB (length bs) bs] ->
  cells_wf cs -> cells_bytes cs = firstn (cells_size cs) (skipn k bs) -> (k + cells_size cs <= length bs)%nat ->
  ro_cells psegs m (A + Z.of_nat k) cs.
Proof.
  intros m A bs k cs [Hwf Hb] Wcs Ebs Hk. split; [exact Wcs|].
  cbn [cells_bytes cbytes] in Hb. rewrite app_nil_r in Hb.
  rewrite <- (firstn_skipn k bs) in Hb.
  apply (proj1 (bytes_at_app _ _ _ _ _)) in Hb. destruct Hb as [_ Hb].
  rewrite length_firstn in Hb. replace (Nat.min k (length bs)) with k in Hb by lia.
  rewrite <- (firstn_skipn (cells_size cs) (skipn k bs)) in Hb.
  apply (proj1 (bytes_at_app _ _ _ _ _)) in Hb. destruct Hb as [Hb _].
  rewrite Ebs. exact Hb.
Qed.

(* byte lists compared by value (vm_compute leaves bv records whose proof parts differ syntactically) *)
Lemma bytes_eq_of_Z : forall l1 l2 : list byte, map bv_unsigned l1 = map bv_unsigned l2 -> l1 = l2.
Proof.
  induction l1 as [|a l1 IH]; intros [|b l2] H; cbn in H; try discriminate; [reflexivity|].
  injection H as Hab Hl. f_equal; [apply bv_eq; exact Hab| apply IH; exact Hl].
Qed.

Lemma cfg_row_cells : forall m lv, 0 <= lv <= 9 ->
  ro_cells psegs m AddrP.d_configuration_table [CB 160 cfg_tab_bytes] ->
  ro_cells psegs m (16 * lv + AddrP.d_configuration_table)
    [C2 (Z_to_bv 64 (cfg_good lv)); C2 (Z_to_bv 64 (cfg_lazy lv)); C2 (Z_to_bv 64 (cfg_nice lv)); C2 (Z_to_bv 64 (cfg_chain lv))].
Proof.
  intros m lv LV H.
  let v := eval vm_compute in cfg_tab_bytes in change cfg_tab_bytes with v in H |- *.
  match type of H with ro_cells _ _ _ [CB _ ?v] =>
    change 160%nat with (length v) in H;
    replace (16 * lv + AddrP.d_configuration_table) with (AddrP.d_configuration_table + Z.of_nat (Z.to_nat (16 * lv))) by lia;
    apply (ro_cells_slice m _ v (Z.to_nat (16 * lv)) _ H);
    [ vm_compute; repeat constructor
    | assert (C : lv = 0 \/ lv = 1 \/ lv = 2 \/ lv = 3 \/ lv = 4 \/ lv = 5 \/ lv = 6 \/ lv = 7 \/ lv = 8 \/ lv = 9) by lia;
      destruct C as [->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]]; apply bytes_eq_of_Z; vm_compute; reflexivity
    | change (length v) with 160%nat; cbn [cells_size csize Nat.add]; lia ]
  end.
Qed.

(* the row's halfwords, zero-extended by lhu, are the zmodel values (all below 2^16) *)
Lemma zx16_small : forall x, 0 <= x < 2^16 -> zx16 (Z_to_bv 64 x) = Z_to_bv 64 x.
Proof.
  intros x H. unfold zx16. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616.
  rewrite (Z.mod_small x 18446744073709551616) by lia. rewrite Z.mod_small by lia. reflexivity.
Qed.

Lemma cfg_rng : forall lv, 0 <= lv <= 9 ->
  0 <= cfg_good lv < 2^16 /\ 0 <= cfg_lazy lv < 2^16 /\ 0 <= cfg_nice lv < 2^16 /\ 0 <= cfg_chain lv < 2^16.
Proof.
  intros lv H.
  assert (C : lv = 0 \/ lv = 1 \/ lv = 2 \/ lv = 3 \/ lv = 4 \/ lv = 5 \/ lv = 6 \/ lv = 7 \/ lv = 8 \/ lv = 9) by lia.
  destruct C as [->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]];
    unfold cfg_good, cfg_lazy, cfg_nice, cfg_chain; vm_compute; repeat split; first [discriminate | reflexivity].
Qed.

Lemma dr_lm2 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo s lv : Z) (jla jpl jmc jml jgd jnc jih jbs jmlen : word) (jmi jsl jmas : list byte),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -32) -> lo + 32 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra] ->
  0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  (s + 5968 <= AddrP.d_configuration_table \/ AddrP.d_configuration_table + 160 <= s) ->
  ro_cells psegs m (s + AddrP.o_deflate_state__level) [C4 (Z_to_bv 64 lv)] -> 0 <= lv <= 9 ->
  ro_cells psegs m AddrP.d_configuration_table [CB 160 cfg_tab_bytes] ->
  rw_cells psegs m (s + 5928) [CB 8 jmi] ->      (* matches and insert, as the one 8-byte store sees them *)
  rw_cells psegs m (s + 5960) [CB 4 jsl] ->      (* slid: no field of the layout yet *)
  rw_cells psegs m (s + AddrP.o_deflate_state__lookahead) [C4 jla] ->
  rw_cells psegs m (s + AddrP.o_deflate_state__prev_length) [C4 jpl] ->
  rw_cells psegs m (s + AddrP.o_deflate_state__max_chain_length) [C4 jmc] ->
  rw_cells psegs m (s + AddrP.o_deflate_state__max_lazy_match) [C4 jml] ->
  rw_cells psegs m (s + AddrP.o_deflate_state__good_match) [C4 jgd] ->
  rw_cells psegs m (s + AddrP.o_deflate_state__nice_match) [C4 jnc] ->
  rw_cells psegs m (s + AddrP.o_deflate_state__ins_h) [C4 jih] ->
  rw_cells psegs m (s + AddrP.o_deflate_state__block_start) [C8 jbs] ->
  rw_cells psegs m (s + AddrP.o_deflate_state__match_length) [C4 jmlen] ->
  rw_cells psegs m (s + AddrP.o_deflate_state__match_available) [CB 8 jmas] ->
  evt psegs (dr_lm2_post F fc ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo s lv m)
    (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_deflateReset + 0x80))) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2
             (Z_to_bv 64 s) (Z_to_bv 64 0) a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (s + 5928)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateReset + 0x80))) fc None m (seg_rom psegs)).
Proof.
  intros until jmas. intros MI ST LOSP FR SR SH S8 SS CTD CLV LVR CTAB HMI HSL H2 H3 H4 H5 H6 H7 H8 H9 H10 H11.
  pose proof (proj1 ST) as LO0.
  pose proof (cfg_row_cells m lv LVR CTAB) as CROW. clear CTAB.
  pose proof (munch_refl [(s + 128, s + 132); (s + 152, s + 156); (s + 152, s + 164); (s + 168, s + 176); (s + 180, s + 196);
                          (s + 204, s + 212); (s + 5928, s + 5936); (s + 5960, s + 5964)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  (* mv a0,s1 ; lw level *)
  zstep. zstep. rewrite (sx32_small lv) by lia.
  (* 1.4: sd zero,0(s2) (matches + insert) ; sw zero,32(s2) (slid) ; auipc ; add ; slli ; add *)
  zstep. zstep. zstep. zstep. zstep. zstep.
  (* the row's address as CROW states it (slli 4 = * 16), in the stepper's address form: the symbolic part, then the
     literal *)
  rewrite (Z.shiftl_mul_pow2 lv 4) by lia. change (2 ^ 4) with 16. rewrite (Z.mul_comm lv 16).
  rewrite (Z.add_comm _ (16 * lv)).
  (* four lhu (the row) ; li 2 ; the ten other stores ; the epilogue (ld ra ; ld s0 ; ld s1 ; ld s2 ; addi sp ; ret) *)
  zstep. zstep. zstep. zstep.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  destruct (cfg_rng lv LVR) as (RG & RL & RN & RC).
  rewrite ?(zx16_small (cfg_good lv) RG), ?(zx16_small (cfg_lazy lv) RL), ?(zx16_small (cfg_nice lv) RN),
          ?(zx16_small (cfg_chain lv) RC) in *.
  apply evt_done; unfold dr_lm2_post; do 8 eexists; split; [reflexivity|];
    split; [eassumption|]; split; [eassumption|]; split; [eassumption|];
    split; [release_frame FR ST (bv_unsigned sp); exact ST|];
    repeat (split; [eassumption|]); eassumption.
Qed.
