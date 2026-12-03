(*         (ZD2_U, deflateSetDictionary,           ): raw walks of deflateSetDictionary on the {02, 13, 14} UBSan image
   (AddrU.f_deflateSetDictionary, 792 bytes), in             's ZdDictRawU style. A 64-byte frame (ra, s0 .. s6), the
   inline deflateStateCheck, the argument checks (dictionary non-NULL, wrap <> 2, wrap = 1 only at INIT_STATE, no
   lookahead), adler32 of the dictionary when wrap = 1, the clear-hash path, the window fills (fill_window) and the
   insert loop, and the epilogue. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.   (* the build's address table: qualified names only, never Import *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (* addr! : compound table addresses *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdRawU ZdSmallRawU ZdResetRawU ZdPrimeRawU ZdReset2RawU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks Require CkModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Ck Require CkStmtDU CkCallDU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

(* zlib 1.4 (                 ; read in the 1.4 UBSan ELF, deflateSetDictionary at fill_window+0x34c .. deflateResetKeep+0xdc,
                                    ; the model row is Api14.deflateSetDictionary14_m). STATEMENT CHANGES, each a
   1.4 code fact:
   - the frame is 80 bytes: ra, s0 .. s7 saved (s7 is new) and one unwritten slot (sd_frame); the epilogue is at + 0x64
     (the offset map had written + 0x6c);
   - a NEW check when wrap = 0 (+ 0xe0 -> + 0x124): `block_start != (ulg)strstart` returns Z_STREAM_ERROR (the row's
     guard); sd_checks reads the two cells and has a third continuation for wrap = 0, which skips the adler test;
   - the setup starts at + 0x130 (the map had left + 0x100); there s1 := &s->insert (s + 5932: `lui ; addw 1836 ;
     add`), kept to the end; the dictionary length waits in s2 and the dictionary in s5 across the memset (1.3.1: s1,
     s2); the saved next_in / avail_in go to s5 / s2 (1.3.1: s2 / s1);
   - after the memset the code also stores slid := 0 (`sw zero,28(s1)`, the 4 bytes at s + 5960): sd_mret takes and
     returns that cell. *)

(** the frame: one unwritten slot, then s7 .. s0, ra *)
Definition sd_frame (j : list byte) (ra s0 s1 s2 s3 s4 s5 s6 s7 : word) : list cell :=
  [CB 8 j; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(* ===================================================================== *)
(** ** the entry, the frame and the state checks *)

(** on an accepted status, the walk reaches + 0xb4 (beqz dictionary) with the frame stored, s0 = the state, a3 = strm,
    a4 = the status, and nothing else written *)
Lemma sd_entry : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv s st dp dl : Z) (za zf : word),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 80 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegs m (pv + AddrU.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegs m (pv + AddrU.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegs m (pv + AddrU.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrU.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegs m (s + AddrU.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> dstatus_ok st ->
  (forall (m0 : mem) (j : list byte) (a5' a6' : word),
     mem_inv psegs m0 -> stk psegs m0 lo (bv_unsigned sp + -80) ->
     rw_cells psegs m0 (bv_unsigned sp + -80) (sd_frame j ra s0 s1 s2 s3 s4 s5 s6 s7) ->
     munch [(bv_unsigned sp + -80, bv_unsigned sp)] m m0 -> wmono psegs m m0 ->
     evt psegs Q
       (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 (Z_to_bv 64 s) s1 (Z_to_bv 64 (-2))
                (Z_to_bv 64 dp) (Z_to_bv 64 dl) (Z_to_bv 64 pv) (Z_to_bv 64 st) a5' a6' a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrU.f_deflateSetDictionary + 0xb4))) fc None m0 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 dl) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrU.f_deflateSetDictionary) fc None m (seg_rom psegs)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST SOK K.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -80, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  assert (STR : -2^31 <= st < 2^31) by (unfold dstatus_ok in SOK; cbn in SOK; lia).
  unfold sd_frame in K.
  carve_frame 80%nat ST.
  (* 1.4: addi sp,-80 ; sd ra s0 s1 s2 s3 s4 s5 s6 s7 ; mv a3,a0 ; li a0,-2 *)
  do 12 zstep.
  (* beqz strm ; andi ; bnez (trap) ; ld zalloc ; beqz ; ld zfree ; beqz ; ld state ; beqz ; andi ; bnez ; ld strm ; beq *)
  zstep. br_f B0. try clear B0.
  zstep. zstep. br_f_by B1 ltac:(apply B1; apply land7_mod8; lia). try clear B1.
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  zstep. zstep. br_f B4. try clear B4.
  zstep. zstep. br_f_by B5 ltac:(apply B5; apply land7_mod8; lia). try clear B5.
  zstep. zstep. br_t B6. try clear B6.
  (* + 0x88: lw status *)
  zstep. rewrite (sx32_small st) by lia.
  match goal with |- evt _ _ (MS _ _ _ _ _ ?M0 _) =>
    assert (TAIL : forall a5' a6' : word,
      evt psegs Q
        (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 (Z_to_bv 64 s) s1 (Z_to_bv 64 (-2))
                 (Z_to_bv 64 dp) (Z_to_bv 64 dl) (Z_to_bv 64 pv) (Z_to_bv 64 st) a5' a6' a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                 t3 t4 t5 t6)
            F (Z_to_bv 64 (addr! (AddrU.f_deflateSetDictionary + 0xb4))) fc None M0 (seg_rom psegs)))
      by (intros a5' a6'; eapply K; eassumption)
  end.
  unfold dstatus_ok in SOK. cbn [In] in SOK.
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

(** the epilogue at + 0x60: the saved registers back, a0 = [v], return *)
Definition sd_ret_post (F : bvmap 5 word) (fc : bv 32) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo : Z)
    (v : Z) (W : list (Z * Z)) (m : mem) (ms' : machine_state) : Prop :=
  exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 v) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3' t4' t5' t6')
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch ((bv_unsigned sp + -80, bv_unsigned sp) :: W) m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned sp).

Lemma sd_epi : forall (m0 m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 x1 x8 x9 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23
     t3 t4 t5 t6 : word) (lo v : Z) (W : list (Z * Z)) (j : list byte),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -80) -> lo + 80 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -80) (sd_frame j ra s0 s1 s2 s3 s4 s5 s6 s7) ->
  munch ((bv_unsigned sp + -80, bv_unsigned sp) :: W) m0 m -> wmono psegs m0 m -> -2^63 <= v < 2^63 ->
  evt psegs (sd_ret_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo v W m0)
    (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 x8 x9 (Z_to_bv 64 v) a1 a2 a3 a4 a5 a6 a7
             x18 x19 x20 x21 x22 x23 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateSetDictionary + 0x64))) fc None m (seg_rom psegs)).
Proof.
  intros until j. intros MI ST LOSP FR MU WM VR. unfold sd_frame in FR.
  pose proof (proj1 ST) as LO0.
  (* 1.4: ld ra s0 s1 s2 s3 s4 s5 s6 s7 ; addi sp ; ret *)
  do 11 zstep.
  apply evt_done. unfold sd_ret_post. do 15 eexists.
  split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
  release_frame FR ST (bv_unsigned sp); exact ST.
Qed.

(** sd_ret_post with a fact [P] of the memory carried across the epilogue (it only loads) *)
Definition sdr_post (F : bvmap 5 word) (fc : bv 32) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo : Z)
    (v : Z) (W : list (Z * Z)) (m : mem) (P : mem -> Prop) (ms' : machine_state) : Prop :=
  exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 v) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3' t4' t5' t6')
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch ((bv_unsigned sp + -80, bv_unsigned sp) :: W) m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned sp) /\ P m'.

Lemma sd_epi_P : forall (P : mem -> Prop) (m0 m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 x1 x8 x9 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23
     t3 t4 t5 t6 : word) (lo v : Z) (W : list (Z * Z)) (j : list byte),
  P m -> mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -80) -> lo + 80 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -80) (sd_frame j ra s0 s1 s2 s3 s4 s5 s6 s7) ->
  munch ((bv_unsigned sp + -80, bv_unsigned sp) :: W) m0 m -> wmono psegs m0 m -> -2^63 <= v < 2^63 ->
  evt psegs (sdr_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo v W m0 P)
    (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 x8 x9 (Z_to_bv 64 v) a1 a2 a3 a4 a5 a6 a7
             x18 x19 x20 x21 x22 x23 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateSetDictionary + 0x64))) fc None m (seg_rom psegs)).
Proof.
  intros until j. intros HP MI ST LOSP FR MU WM VR. unfold sd_frame in FR.
  pose proof (proj1 ST) as LO0.
  (* 1.4: ld ra s0 s1 s2 s3 s4 s5 s6 s7 ; addi sp ; ret *)
  do 11 zstep.
  apply evt_done. unfold sdr_post. do 15 eexists.
  split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
  split; [release_frame FR ST (bv_unsigned sp); exact ST | exact HP].
Qed.

(* ===================================================================== *)
(** ** + 0xac: the argument checks *)

(** the dictionary is non-NULL; wrap = 2, wrap = 1 off INIT_STATE, a lookahead, or (1.4) wrap = 0 with
    block_start <> strstart return Z_STREAM_ERROR through the epilogue at + 0x64; otherwise, wrap <> 0: + 0xe8 (the
    adler test) with a0 = 1, s3 = wrap, s4 = strm; wrap = 0: + 0x130 (the setup) with a0 still -2, s3 = 0, s4 = strm.
    [sp] is the frame's sp *)
Lemma sd_checks : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra gp tp t0 t1 t2 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (sp s st dp dl pv w la bs ss : Z),
  mem_inv psegs m -> 0 < s -> s + 2^13 <= 2^64 -> 0 < dp < 2^64 -> -2^31 <= st < 2^31 ->
  -2^31 <= w < 2^31 -> 0 <= la < 2^31 -> -2^63 <= bs < 2^63 -> 0 <= ss < 2^31 ->
  ro_cells psegs m (s + AddrU.o_deflate_state__wrap) [C4 (Z_to_bv 64 w)] ->
  ro_cells psegs m (s + AddrU.o_deflate_state__lookahead) [C4 (Z_to_bv 64 la)] ->
  ro_cells psegs m (s + AddrU.o_deflate_state__block_start) [C8 (Z_to_bv 64 bs)] ->
  ro_cells psegs m (s + AddrU.o_deflate_state__strstart) [C4 (Z_to_bv 64 ss)] ->
  ((w = 2 \/ (w = 1 /\ st <> 42) \/ la <> 0 \/ (w = 0 /\ bs <> ss)) ->
     forall a4' a5' s4' : word,
     evt psegs Q
       (MS (mkR ra (Z_to_bv 64 sp) gp tp t0 t1 t2 (Z_to_bv 64 s) s1 (Z_to_bv 64 (-2)) (Z_to_bv 64 dp) (Z_to_bv 64 dl)
                (Z_to_bv 64 pv) a4' a5' a6 a7 s2 (Z_to_bv 64 w) s4' s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrU.f_deflateSetDictionary + 0x64))) fc None m (seg_rom psegs))) ->
  (w <> 2 -> (w = 1 -> st = 42) -> la = 0 -> w <> 0 ->
     forall a5' : word,
     evt psegs Q
       (MS (mkR ra (Z_to_bv 64 sp) gp tp t0 t1 t2 (Z_to_bv 64 s) s1 (Z_to_bv 64 1) (Z_to_bv 64 dp) (Z_to_bv 64 dl)
                (Z_to_bv 64 pv) (Z_to_bv 64 0) a5' a6 a7 s2 (Z_to_bv 64 w) (Z_to_bv 64 pv) s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrU.f_deflateSetDictionary + 0xe8))) fc None m (seg_rom psegs))) ->
  (w = 0 -> la = 0 -> bs = ss ->
     forall a4' a5' : word,
     evt psegs Q
       (MS (mkR ra (Z_to_bv 64 sp) gp tp t0 t1 t2 (Z_to_bv 64 s) s1 (Z_to_bv 64 (-2)) (Z_to_bv 64 dp) (Z_to_bv 64 dl)
                (Z_to_bv 64 pv) a4' a5' a6 a7 s2 (Z_to_bv 64 0) (Z_to_bv 64 pv) s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrU.f_deflateSetDictionary + 0x130))) fc None m (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra (Z_to_bv 64 sp) gp tp t0 t1 t2 (Z_to_bv 64 s) s1 (Z_to_bv 64 (-2)) (Z_to_bv 64 dp) (Z_to_bv 64 dl)
             (Z_to_bv 64 pv) (Z_to_bv 64 st) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateSetDictionary + 0xb4))) fc None m (seg_rom psegs)).
Proof.
  intros until ss. intros MI S0 SH DPR STR WR LAR BSR SSR CW CLA CBS CSS KE KP K0.
  (* beqz dictionary *)
  zstep. br_f B0. try clear B0.
  (* lw wrap ; li a5,2 ; beq *)
  zstep. rewrite (sx32_small w) by lia.
  zstep. zstep.
  destruct (Z.eq_dec w 2) as [W2|W2].
  { br_t B1. try clear B1. apply KE. left; exact W2. }
  rewrite (bv_eqb_neq _ _ (lit_neq w 2 ltac:(lia) ltac:(lia) W2)). cbv beta iota.
  (* + 0xd4: lw lookahead ; bnez ; mv s4,a3 ; beqz s3 ; (wrap <> 0) li a0,1 ;
     (wrap = 0, + 0x124) ld block_start ; lwu strstart ; bne *)
  assert (LK : forall a5' : word, (w = 1 -> st = 42) ->
    evt psegs Q
      (MS (mkR ra (Z_to_bv 64 sp) gp tp t0 t1 t2 (Z_to_bv 64 s) s1 (Z_to_bv 64 (-2)) (Z_to_bv 64 dp) (Z_to_bv 64 dl)
               (Z_to_bv 64 pv) (Z_to_bv 64 st) a5' a6 a7 s2 (Z_to_bv 64 w) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrU.f_deflateSetDictionary + 0xd4))) fc None m (seg_rom psegs))).
  { intros a5' HW1.
    zstep. rewrite (sx32_small la) by lia. zstep.
    destruct (Z.eq_dec la 0) as [L0|L0].
    2: { br_t B4. try clear B4. apply KE. right; right; left; exact L0. }
    br_f B4. try clear B4. zstep. zstep.
    destruct (Z.eq_dec w 0) as [W0|W0].
    - subst w. br_t B5. try clear B5.
      zstep. zstep.
      replace (zx32 (Z_to_bv 64 ss)) with (Z_to_bv 64 ss)
        by (unfold zx32; rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus; change (2 ^ Z.of_N 64) with (2^64);
            rewrite (Z.mod_small ss (2^64)) by lia; rewrite (Z.mod_small ss (2^32)) by lia; reflexivity).
      zstep.
      destruct (Z.eq_dec bs ss) as [BE|BN].
      + subst bs. br_f B6. try clear B6. subst la. exact (K0 eq_refl eq_refl eq_refl _ _).
      + rewrite (bv_eqb_neq _ _ (lit_neq bs ss ltac:(lia) ltac:(lia) BN)). cbn [negb]. cbv beta iota.
        apply KE. right; right; right; split; [reflexivity | exact BN].
    - rewrite (bv_eqb_neq _ _ (lit_neq w 0 ltac:(lia) ltac:(lia) W0)). cbv beta iota.
      zstep. subst la. exact (KP W2 HW1 eq_refl W0 _). }
  (* li a5,1 ; bne *)
  zstep. zstep.
  destruct (Z.eq_dec w 1) as [W1|W1].
  - subst w. br_f B2. try clear B2.
    (* li a5,42 ; bne status *)
    zstep. zstep.
    destruct (Z.eq_dec st 42) as [S42|S42].
    + subst st. br_f B3. try clear B3. exact (LK _ (fun _ => eq_refl)).
    + rewrite (bv_eqb_neq _ _ (lit_neq st 42 ltac:(lia) ltac:(lia) S42)). cbn [negb]. cbv beta iota.
      apply KE. right; left; split; [reflexivity | exact S42].
  - rewrite (bv_eqb_neq _ _ (lit_neq w 1 ltac:(lia) ltac:(lia) W1)). cbn [negb]. cbv beta iota.
    exact (LK _ (fun H => False_ind _ (W1 H))).
Qed.

(* ===================================================================== *)
(** ** + 0xe8: adler32 of the dictionary when wrap = 1 *)

(** wrap = 1: strm->adler = adler32(strm->adler, dictionary, dictLength) (s1 = dictionary, s2 = dictLength across the
    call); otherwise nothing. Both reach + 0x130 (lw w_size) with a1 = dictionary, a2 = dictLength, a3 = strm *)
Lemma sd_adler : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra gp tp t0 t1 t2 s1 a4 a5 a6 a7 s2 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (sp lo s dp pv w ad : Z) (d : list byte),
  @CkStmtDU.ck_libDU (PropExec.mkFP F fc) -> -2^31 <= w < 2^31 ->
  mem_inv psegs m -> stk psegs m lo sp -> AddrU.img_hi <= lo -> lo + 128 <= sp -> sp < 2^64 ->
  0 < pv -> pv + 112 <= 2^64 -> (pv + 112 <= lo \/ sp <= pv) ->
  bytes_at psegs m dp d -> 0 < dp -> dp + Z.of_nat (length d) <= lo -> Z.of_nat (length d) < 2^32 ->
  rw_cells psegs m (pv + AddrU.o_z_stream__adler) [C8 (Z_to_bv 64 ad)] -> 0 <= ad < 2^64 ->
  (w = 1 -> forall (m1 : mem) (ra' t0' t1' t2' a4' a5' a6' a7' t3' t4' t5' t6' : word),
     mem_inv psegs m1 -> stk psegs m1 lo sp ->
     munch [(pv + AddrU.o_z_stream__adler, pv + AddrU.o_z_stream__adler + 8); (sp - 128, sp)] m m1 -> wmono psegs m m1 ->
     rw_cells psegs m1 (pv + AddrU.o_z_stream__adler) [C8 (Z_to_bv 64 (CkModel.adler32_z_model ad (map bv_unsigned d)))] ->
     evt psegs Q
       (MS (mkR ra' (Z_to_bv 64 sp) gp tp t0' t1' t2' (Z_to_bv 64 s) (Z_to_bv 64 dp)
                (Z_to_bv 64 (CkModel.adler32_z_model ad (map bv_unsigned d))) (Z_to_bv 64 dp) (Z_to_bv 64 (Z.of_nat (length d)))
                (Z_to_bv 64 pv) a4' a5' a6' a7' (Z_to_bv 64 (Z.of_nat (length d))) (Z_to_bv 64 w) (Z_to_bv 64 pv)
                s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F (Z_to_bv 64 (addr! (AddrU.f_deflateSetDictionary + 0x130))) fc None m1 (seg_rom psegs))) ->
  (w <> 1 ->
     evt psegs Q
       (MS (mkR ra (Z_to_bv 64 sp) gp tp t0 t1 t2 (Z_to_bv 64 s) s1 (Z_to_bv 64 1) (Z_to_bv 64 dp)
                (Z_to_bv 64 (Z.of_nat (length d))) (Z_to_bv 64 pv) a4 a5 a6 a7 s2 (Z_to_bv 64 w) (Z_to_bv 64 pv)
                s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrU.f_deflateSetDictionary + 0x130))) fc None m (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra (Z_to_bv 64 sp) gp tp t0 t1 t2 (Z_to_bv 64 s) s1 (Z_to_bv 64 1) (Z_to_bv 64 dp)
             (Z_to_bv 64 (Z.of_nat (length d))) (Z_to_bv 64 pv) a4 a5 a6 a7 s2 (Z_to_bv 64 w) (Z_to_bv 64 pv)
             s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateSetDictionary + 0xe8))) fc None m (seg_rom psegs)).
Proof.
  intros until d. intros CK WR MI ST LOHI LOSP SPH PV0 PVH PVS BY DP0 DPL DLR CAD ADR KA KN.
  pose proof (proj1 ST) as LO0.
  destruct (Z.eq_dec w 1) as [W1|W1].
  2: { (* bne s3,a0: taken *)
       zstep. rewrite (bv_eqb_neq _ _ (lit_neq w 1 ltac:(lia) ltac:(lia) W1)). cbn [negb]. cbv beta iota.
       exact (KN W1). }
  subst w.
  zstep. br_f B0. try clear B0.
  (* ld a0, adler(a3) ; mv s1,a1 ; mv s2,a2 ; jal adler32 *)
  zstep. zstep. zstep. zstep.
  eapply evt_cut.
  { eapply (CkCallDU.adler32_evt F fc CK (Z_to_bv 64 (addr! (AddrU.f_deflateSetDictionary + 0xfc))) sp ad dp
              (Z.of_nat (length d)) (Z.of_nat (length d)) lo d m);
      [exact BY| reflexivity| lia| lia| lia| lia| rewrite Z.mod_small by lia; reflexivity| exact ST| lia| lia| lia
      | intros _; lia| exact MI| reflexivity]. }
  cbv beta. intros ms1 (t0a & t1a & t2a & a1a & a2a & a3a & a4a & a5a & a6a & a7a & t3a & t4a & t5a & t6a & m1 & E1 & MU1 & WM1
                       & MI1 & ST1).
  subst ms1.
  assert (CAD1 : rw_cells psegs m1 (pv + AddrU.o_z_stream__adler) [C8 (Z_to_bv 64 ad)])
    by (eapply rw_cells_transport; [exact CAD| exact MU1| exact WM1| cbn; lia]).
  assert (MU2 : munch [(pv + AddrU.o_z_stream__adler, pv + AddrU.o_z_stream__adler + 8); (sp - 128, sp)] m m1)
    by (eapply munch_weaken; [| exact MU1]; unfold sub_fp; cbn [outside]; intros; lia).
  clear MU1 CAD.
  (* mv a2,s2 ; mv a1,s1 ; mv a3,s4 ; sd a0, adler(s4) ; (1.4) j + 0x130 *)
  zstep. zstep. zstep. zstep. zstep.
  eapply (KA eq_refl); eassumption.
Qed.

(* ===================================================================== *)
(** ** + 0x100 .. + 0x1c8: wrap = 0, the window-size test, CLEAR_HASH, the dictionary's tail, the stream's input *)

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

(** + 0x130: lw w_size ; (1.4) lui ; addw ; add s1 = &s->insert ; sw zero,wrap ; bgeu len,w_size. A short dictionary
    goes to + 0x1d8 (a0 = len); a long one to + 0x150 (bnez wrap): on to the tail at + 0x1c0 when wrap was not 0, else
    CLEAR_HASH at + 0x154. s1 = s + 5932 from here to the end *)
Lemma sd_pre1 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra gp tp t0 t1 t2 s1 a0 a4 a5 a6 a7 s2 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 jw : word)
    (sp s dp len pv w ws : Z),
  mem_inv psegs m -> 0 < s -> s + 2^13 <= 2^64 ->
  0 <= len < 2^32 -> -2^31 <= w < 2^31 -> 0 < ws < 2^31 ->
  ro_cells psegs m (s + AddrU.o_deflate_state__w_size) [C4 (Z_to_bv 64 ws)] ->
  rw_cells psegs m (s + AddrU.o_deflate_state__wrap) [C4 jw] ->
  (forall m1 : mem, mem_inv psegs m1 -> munch [(s + 48, s + 52)] m m1 -> wmono psegs m m1 ->
     rw_cells psegs m1 (s + AddrU.o_deflate_state__wrap) [C4 (Z_to_bv 64 0)] ->
     (len < ws -> forall a4' : word,
        evt psegs Q
          (MS (mkR ra (Z_to_bv 64 sp) gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 (s + 5932)) (Z_to_bv 64 len)
                   (Z_to_bv 64 dp) (Z_to_bv 64 len)
                   (Z_to_bv 64 pv) a4' a5 a6 a7 s2 (Z_to_bv 64 w) (Z_to_bv 64 pv) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 (addr! (AddrU.f_deflateSetDictionary + 0x1d8))) fc None m1 (seg_rom psegs)))
     /\ (ws <= len -> w <> 0 -> forall a4' : word,
        evt psegs Q
          (MS (mkR ra (Z_to_bv 64 sp) gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 (s + 5932)) (Z_to_bv 64 ws)
                   (Z_to_bv 64 dp) (Z_to_bv 64 len)
                   (Z_to_bv 64 pv) a4' a5 a6 a7 s2 (Z_to_bv 64 w) (Z_to_bv 64 pv) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 (addr! (AddrU.f_deflateSetDictionary + 0x1c0))) fc None m1 (seg_rom psegs)))
     /\ (ws <= len -> w = 0 -> forall a4' : word,
        evt psegs Q
          (MS (mkR ra (Z_to_bv 64 sp) gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 (s + 5932)) (Z_to_bv 64 ws)
                   (Z_to_bv 64 dp) (Z_to_bv 64 len)
                   (Z_to_bv 64 pv) a4' a5 a6 a7 s2 (Z_to_bv 64 0) (Z_to_bv 64 pv) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 (addr! (AddrU.f_deflateSetDictionary + 0x154))) fc None m1 (seg_rom psegs)))) ->
  evt psegs Q
    (MS (mkR ra (Z_to_bv 64 sp) gp tp t0 t1 t2 (Z_to_bv 64 s) s1 a0 (Z_to_bv 64 dp) (Z_to_bv 64 len) (Z_to_bv 64 pv)
             a4 a5 a6 a7 s2 (Z_to_bv 64 w) (Z_to_bv 64 pv) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateSetDictionary + 0x130))) fc None m (seg_rom psegs)).
Proof.
  intros until ws. intros MI S0 SH LR WR WSR CWS CWR K.
  pose proof (munch_refl [(s + 48, s + 52)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* lw w_size ; lui a4,1 ; addw s1,a4,1836 ; add s1,s0,s1 ; sw zero,wrap *)
  zstep. rewrite (sx32_small ws) by lia.
  zstep. zstep. zstep. zstep.
  edestruct K as (K1 & K2 & K3); [eassumption | eassumption | eassumption | eassumption |].
  (* bgeu len,w_size *)
  zstep.
  destruct (Z_lt_le_dec len ws) as [LT|GE].
  - ubf B0. try clear B0. zstep. zstep. exact (K1 LT _).
  - ubt B0. try clear B0.
    (* + 0x150: bnez wrap *)
    zstep.
    destruct (Z.eq_dec w 0) as [W0|W0].
    + subst w. br_f B1. try clear B1. exact (K3 GE eq_refl _).
    + rewrite (bv_eqb_neq _ _ (lit_neq w 0 ltac:(lia) ltac:(lia) W0)). cbn [negb]. cbv beta iota.
      exact (K2 GE W0 _).
Qed.

(** + 0x154 (wrap = 0, a long dictionary): CLEAR_HASH's head[hash_size - 1] = 0, then memset(head, 0, 2 * (hash_size -
    1)) with ra = + 0x1a0, (1.4) s2 = len, s5 = dictionary, s1 kept (ZdParamsRawU.dp_sw's sequence) *)
Lemma sd_clear : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra gp tp t0 t1 t2 s1 a4 a5 a6 a7 s2 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 jlast : word)
    (sp s dp len pv ws hs ph : Z),
  mem_inv psegs m -> 0 < s -> s + 2^13 <= 2^64 ->
  ro_cells psegs m (s + AddrU.o_deflate_state__hash_size) [C4 (Z_to_bv 64 hs)] -> 1 <= hs < 2^31 ->
  ro_cells psegs m (s + AddrU.o_deflate_state__head) [C8 (Z_to_bv 64 ph)] ->
  0 < ph -> ph mod 2 = 0 -> ph + 2 * hs <= 2^64 ->
  rw_cells psegs m (ph + 2 * (hs - 1)) [C2 jlast] ->
  (forall (m1 : mem) (a4' a5' : word),
     mem_inv psegs m1 -> munch [(ph + 2 * (hs - 1), ph + 2 * hs)] m m1 -> wmono psegs m m1 ->
     rw_cells psegs m1 (ph + 2 * (hs - 1)) [C2 (Z_to_bv 64 0)] ->
     evt psegs Q
       (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_deflateSetDictionary + 0x1a0))) (Z_to_bv 64 sp) gp tp t0 t1 t2 (Z_to_bv 64 s)
                s1 (Z_to_bv 64 ph) (Z_to_bv 64 0) (Z_to_bv 64 (2 * (hs - 1)))
                (Z_to_bv 64 (ph + 2 * (hs - 1))) a4' a5' a6 a7 (Z_to_bv 64 len) (Z_to_bv 64 0) (Z_to_bv 64 pv)
                (Z_to_bv 64 dp) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrU.f_memset) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra (Z_to_bv 64 sp) gp tp t0 t1 t2 (Z_to_bv 64 s) s1 (Z_to_bv 64 ws) (Z_to_bv 64 dp) (Z_to_bv 64 len)
             (Z_to_bv 64 pv) a4 a5 a6 a7 s2 (Z_to_bv 64 0) (Z_to_bv 64 pv) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateSetDictionary + 0x154))) fc None m (seg_rom psegs)).
Proof.
  intros until ph. intros MI S0 SH CHS HSR CHD PH0 PH2 PHH CL K.
  pose proof (munch_refl [(ph + 2 * (hs - 1), ph + 2 * hs)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* mv s2,a2 ; lw hash_size ; ld head ; addi ; slli ; srli ; add ; bltu (no wrap) *)
  zstep. zstep. rewrite (sx32_small hs) by lia. zstep. zstep. zstep. zstep. rewrite (lsl32_srl31 hs) in * by lia.
  zstep. zstep. ubf B3. try clear B3.
  (* snez ; seqz ; xor ; beqz (the p + i guard) ; beqz head *)
  zstep. zstep. zstep. rewrite (ptr_guard_xor ph (ph + 2 * (hs - 1))) by lia. zstep. ubf B4. try clear B4.
  zstep. ubf B5. try clear B5.
  (* andi ; bnez (alignment) *)
  zstep. zstep.
  br_f_by B6 ltac:(apply B6; change 1 with (Z.ones 1); rewrite Z.land_ones by lia; change (2 ^ 1) with 2;
                   Z.div_mod_to_equations; lia). try clear B6.
  (* sh zero ; mv s5,a1 ; li a1,0 ; jal memset *)
  remember (ph + 2 * (hs - 1)) as ha eqn:Eha in *.
  zstep. zstep. zstep. zstep.
  subst ha.
  replace (Z.land (ph + 2 * (hs - 1)) 1) with 0
    by (change 1 with (Z.ones 1); rewrite Z.land_ones by lia; change (2 ^ 1) with 2; Z.div_mod_to_equations; lia).
  eapply K; eassumption.
Qed.

(** + 0x1a0 (back from memset): a1 = dictionary, a3 = strm, a0 = w_size, insert = block_start = strstart = 0,
    (1.4) slid = 0 (the 4 bytes at s + 5960, `sw zero,28(s1)`), a2 = len, on to + 0x1c0 *)
Lemma sd_mret : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 j1 j2 j3 : word) (jsl : list byte)
    (sp s dp len pv w ws : Z),
  mem_inv psegs m -> 0 < s -> s + 2^13 <= 2^64 -> 0 < ws < 2^31 ->
  ro_cells psegs m (s + AddrU.o_deflate_state__w_size) [C4 (Z_to_bv 64 ws)] ->
  rw_cells psegs m (s + AddrU.o_deflate_state__insert) [C4 j1] ->
  rw_cells psegs m (s + 5960) [CB 4 jsl] ->
  rw_cells psegs m (s + AddrU.o_deflate_state__block_start) [C8 j2] ->
  rw_cells psegs m (s + AddrU.o_deflate_state__strstart) [C4 j3] ->
  (forall (m1 : mem) (a2' : word),
     mem_inv psegs m1 ->
     munch [(s + 152, s + 160); (s + 172, s + 176); (s + 5932, s + 5936); (s + 5960, s + 5964)] m m1 ->
     wmono psegs m m1 ->
     rw_cells psegs m1 (s + AddrU.o_deflate_state__insert) [C4 (Z_to_bv 64 0)] ->
     rw_cells psegs m1 (s + 5960) [C4 (Z_to_bv 64 0)] ->
     rw_cells psegs m1 (s + AddrU.o_deflate_state__block_start) [C8 (Z_to_bv 64 0)] ->
     rw_cells psegs m1 (s + AddrU.o_deflate_state__strstart) [C4 (Z_to_bv 64 0)] ->
     evt psegs Q
       (MS (mkR ra (Z_to_bv 64 sp) gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 (s + 5932)) (Z_to_bv 64 ws) (Z_to_bv 64 dp)
                (Z_to_bv 64 len) (Z_to_bv 64 pv) a4 a5 a6 a7 (Z_to_bv 64 len) (Z_to_bv 64 w) (Z_to_bv 64 pv)
                (Z_to_bv 64 dp) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrU.f_deflateSetDictionary + 0x1c0))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra (Z_to_bv 64 sp) gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 (s + 5932)) a0 a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 len) (Z_to_bv 64 w) (Z_to_bv 64 pv) (Z_to_bv 64 dp) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateSetDictionary + 0x1a0))) fc None m (seg_rom psegs)).
Proof.
  intros until ws. intros MI S0 SH WSR CWS CI CSL CB CS K.
  pose proof (munch_refl [(s + 152, s + 160); (s + 172, s + 176); (s + 5932, s + 5936); (s + 5960, s + 5964)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  (* 1.4: mv a1,s5 ; mv a3,s4 ; lw w_size ; sw zero,0(s1) (insert) ; sw zero,28(s1) (slid) ; sd zero,block_start ;
     sw zero,strstart ; mv a2,s2 *)
  zstep. zstep. zstep. rewrite (sx32_small ws) by lia. zstep. zstep. zstep. zstep. zstep.
  eapply K; eassumption.
Qed.

(** + 0x1c0 (a long dictionary): a1 = dictionary + (len - w_size) (UBSan's pointer check), on to + 0x1d8 with
    a0 = w_size *)
Lemma sd_tail : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra gp tp t0 t1 t2 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (sp s dp len ws : Z),
  0 < ws -> ws <= len -> len < 2^32 -> 0 < dp -> dp + len <= 2^64 ->
  (forall a4' : word,
     evt psegs Q
       (MS (mkR ra (Z_to_bv 64 sp) gp tp t0 t1 t2 (Z_to_bv 64 s) s1 (Z_to_bv 64 ws) (Z_to_bv 64 (dp + (len - ws)))
                (Z_to_bv 64 (len - ws)) a3 a4' a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrU.f_deflateSetDictionary + 0x1d8))) fc None m (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra (Z_to_bv 64 sp) gp tp t0 t1 t2 (Z_to_bv 64 s) s1 (Z_to_bv 64 ws) (Z_to_bv 64 dp) (Z_to_bv 64 len)
             a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateSetDictionary + 0x1c0))) fc None m (seg_rom psegs)).
Proof.
  intros until ws. intros WS0 WSL LEN DP0 DPH K.
  (* subw ; slli ; srli ; xori ; bltu (no wrap) ; add *)
  zstep. zstep. zstep. zstep. zstep.
  rewrite zext_swrap32s, (Z.mod_small (len - ws)) by lia. rewrite lxor_ones64 by lia.
  ubf B0. try clear B0. zstep.
  exact (K _).
Qed.

(** + 0x1d8: (1.4) s5 = strm->next_in, s2 = strm->avail_in (lw), next_in = the dictionary's tail, avail_in = its
    length, a0 = s; then the call of fill_window at + 0x1ec *)
Lemma sd_setup : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra gp tp t0 t1 t2 s1 a2 a4 a5 a6 a7 s2 s3 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ni : word)
    (sp s pv dp' n ai : Z),
  mem_inv psegs m -> 0 < pv -> pv + 112 <= 2^64 -> 0 <= n < 2^32 -> -2^31 <= ai < 2^31 ->
  rw_cells psegs m (pv + AddrU.o_z_stream__next_in) [C8 ni] ->
  rw_cells psegs m (pv + AddrU.o_z_stream__avail_in) [C4 (Z_to_bv 64 ai)] ->
  (forall m1 : mem,
     mem_inv psegs m1 -> munch [(pv, pv + 12)] m m1 -> wmono psegs m m1 ->
     rw_cells psegs m1 (pv + AddrU.o_z_stream__next_in) [C8 (Z_to_bv 64 dp')] ->
     rw_cells psegs m1 (pv + AddrU.o_z_stream__avail_in) [C4 (Z_to_bv 64 n)] ->
     evt psegs Q
       (MS (mkR ra (Z_to_bv 64 sp) gp tp t0 t1 t2 (Z_to_bv 64 s) s1 (Z_to_bv 64 s) (Z_to_bv 64 dp') a2
                (Z_to_bv 64 pv) a4 a5 a6 a7 (Z_to_bv 64 ai) s3 (Z_to_bv 64 pv) ni s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrU.f_deflateSetDictionary + 0x1ec))) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra (Z_to_bv 64 sp) gp tp t0 t1 t2 (Z_to_bv 64 s) s1 (Z_to_bv 64 n) (Z_to_bv 64 dp') a2 (Z_to_bv 64 pv)
             a4 a5 a6 a7 s2 s3 (Z_to_bv 64 pv) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateSetDictionary + 0x1d8))) fc None m (seg_rom psegs)).
Proof.
  intros until ai. intros MI PV0 PVH NR AIR CNI CAI K.
  pose proof (munch_refl [(pv, pv + 12)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* 1.4: ld s5,next_in ; lw s2,avail_in ; sd a1,next_in ; sw a0,avail_in ; mv a0,s0 *)
  zstep. zstep. rewrite (sx32_small ai) by lia. zstep. zstep. zstep.
  eapply K; eassumption.
Qed.
