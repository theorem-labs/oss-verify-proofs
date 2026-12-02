(*                       (api r2          PLAIN, lps         ): D17b/DP/Tr2/Pf/P_tr_T.v = the r2 walk of target_run's
   prologue (segment P_S01_T),                 11-15                      r2 changes: frame 1328 (scratch [SPF, +80),
   band A = 23 words at SPF+80, the op spill word and the FNV prime at SPF+264 / +272, line @280, V @520, locals @1168,
   saves @1224: relative to the entry sp every cell but the band end sits where 11-15 had it); cfgA in s6 and L in s10
   (11-15: s2 / s3); the band words pay / pay_len / seed are words 11 / 12 / 13, c0 & 3 is word 14, L is stored at
   word 0 by the tail; the r2 tail writes the r2 loop register file. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocRep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


(** ** Band A [SPF+80, SPF+264) while the prologue fills it: 23 arbitrary words, word i = slot 80 + 8 i *)
Definition band_of (zs : list Z) : list cell :=
  [C8 (Z_to_bv 64 (nth 0 zs 0)); C8 (Z_to_bv 64 (nth 1 zs 0)); C8 (Z_to_bv 64 (nth 2 zs 0)); C8 (Z_to_bv 64 (nth 3 zs 0));
   C8 (Z_to_bv 64 (nth 4 zs 0)); C8 (Z_to_bv 64 (nth 5 zs 0)); C8 (Z_to_bv 64 (nth 6 zs 0)); C8 (Z_to_bv 64 (nth 7 zs 0));
   C8 (Z_to_bv 64 (nth 8 zs 0)); C8 (Z_to_bv 64 (nth 9 zs 0)); C8 (Z_to_bv 64 (nth 10 zs 0)); C8 (Z_to_bv 64 (nth 11 zs 0));
   C8 (Z_to_bv 64 (nth 12 zs 0)); C8 (Z_to_bv 64 (nth 13 zs 0)); C8 (Z_to_bv 64 (nth 14 zs 0)); C8 (Z_to_bv 64 (nth 15 zs 0));
   C8 (Z_to_bv 64 (nth 16 zs 0)); C8 (Z_to_bv 64 (nth 17 zs 0)); C8 (Z_to_bv 64 (nth 18 zs 0)); C8 (Z_to_bv 64 (nth 19 zs 0));
   C8 (Z_to_bv 64 (nth 20 zs 0)); C8 (Z_to_bv 64 (nth 21 zs 0)); C8 (Z_to_bv 64 (nth 22 zs 0))].

Lemma band_of_zcells : forall zs, length zs = 23%nat -> zcells zs = band_of zs.
Proof. intros zs L. do 24 (destruct zs as [|? zs]; [cbn in L; try lia|]); [| cbn in L; lia]. reflexivity. Qed.

(** the band after tr_T0 (payload @168 = word 11, payload_len @176 = 12, seed @184 = 13) *)
Definition t0_band (zs : list Z) (payA PL seed : Z) : list Z :=
  [nth 0 zs 0; nth 1 zs 0; nth 2 zs 0; nth 3 zs 0; nth 4 zs 0; nth 5 zs 0; nth 6 zs 0; nth 7 zs 0; nth 8 zs 0; nth 9 zs 0; nth 10 zs 0;
   payA; PL; seed; nth 14 zs 0; nth 15 zs 0; nth 16 zs 0; nth 17 zs 0; nth 18 zs 0; nth 19 zs 0; nth 20 zs 0; nth 21 zs 0;
   nth 22 zs 0].

(** ** The freshly carved 1,328-byte frame re-read in target_run's r2 layout (Tr2/PSpFrame header) *)
Lemma frame_recast : forall m A junk, rw_cells psegs m A [CB 1328 junk] ->
  exists (scr : list byte) (zs : list Z) (hn pr : Z) (line vjunk loc : list byte) (svj : list Z),
    rw_cells psegs m A [CB 80 scr] /\ rw_cells psegs m (A + 80) (band_of zs) /\ length zs = 23%nat
    /\ rw_cells psegs m (A + 264) [C8 (Z_to_bv 64 hn); C8 (Z_to_bv 64 pr)] /\ rw_cells psegs m (A + 280) [CB 240 line]
    /\ rw_cells psegs m (A + 520) [CB 648 vjunk] /\ rw_cells psegs m (A + 1168) [CB 56 loc]
    /\ rw_cells psegs m (A + 1224) (zcells svj) /\ length svj = 13%nat.
Proof.
  intros m A junk H.
  assert (L : length junk = 1328%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  set (s1 := skipn 80 junk). set (s2 := skipn 184 s1). set (s3 := skipn 16 s2). set (s4 := skipn 240 s3). set (s5 := skipn 648 s4).
  set (s6 := skipn 56 s5).
  assert (R : rw_cells psegs m A ([CB 80 (firstn 80 junk)] ++ CB (8 * 23) (firstn 184 s1) :: ([] ++ CB (8 * 2) (firstn 16 s2) ::
              [CB 240 (firstn 240 s3); CB 648 (firstn 648 s4); CB 56 (firstn 56 s5)] ++ CB (8 * 13) s6 :: []))).
  { eapply rw_cells_recast; [exact H| | | reflexivity].
    - subst s1 s2 s3 s4 s5 s6. cbn. rewrite !length_firstn, !length_skipn. repeat split; lia.
    - cbn [cells_bytes cbytes app]. rewrite !app_nil_r.
      subst s6. rewrite (firstn_skipn 56 s5).
      subst s5. rewrite (firstn_skipn 648 s4).
      subst s4. rewrite (firstn_skipn 240 s3).
      subst s3. rewrite (firstn_skipn 16 s2).
      subst s2. rewrite (firstn_skipn 184 s1).
      subst s1. rewrite (firstn_skipn 80 junk). reflexivity. }
  apply rw_cells_cb_words in R.
  rewrite (app_assoc [CB 80 (firstn 80 junk)] (zcells (zjunks 23 (firstn 184 s1)))) in R.
  apply rw_cells_cb_words in R.
  rewrite (app_assoc ([CB 80 (firstn 80 junk)] ++ zcells (zjunks 23 (firstn 184 s1))) (zcells (zjunks 2 (firstn 16 s2)))) in R.
  rewrite (app_assoc (([CB 80 (firstn 80 junk)] ++ zcells (zjunks 23 (firstn 184 s1))) ++ zcells (zjunks 2 (firstn 16 s2))) [_; _; _]) in R.
  apply rw_cells_cb_words in R. rewrite app_nil_r in R.
  (* split *)
  apply (proj1 (rw_cells_app psegs m A _ _)) in R. destruct R as [R R7].
  apply (proj1 (rw_cells_app psegs m A _ _)) in R. destruct R as [R R456].
  apply (proj1 (rw_cells_app psegs m A _ _)) in R. destruct R as [R R3].
  apply (proj1 (rw_cells_app psegs m A _ _)) in R. destruct R as [R1 R2].
  rewrite ?cells_size_app, ?zcells_size, ?zjunks_length in R7. rewrite ?cells_size_app, ?zcells_size, ?zjunks_length in R456.
  rewrite ?cells_size_app, ?zcells_size, ?zjunks_length in R3. rewrite ?cells_size_app, ?zcells_size, ?zjunks_length in R2.
  cbn [cells_size csize app length Nat.mul Nat.add] in R7, R456, R3, R2.
  apply (proj1 (rw_cells_app psegs m _ [_] [_; _])) in R456. destruct R456 as [R4 R56]. cbn [cells_size csize Nat.add] in R56.
  apply (proj1 (rw_cells_app psegs m _ [_] [_])) in R56. destruct R56 as [R5 R6]. cbn [cells_size csize Nat.add] in R6.
  exists (firstn 80 junk), (zjunks 23 (firstn 184 s1)), (zjunk (firstn 8 (firstn 16 s2))), (zjunk (firstn 8 (skipn 8 (firstn 16 s2)))),
         (firstn 240 s3), (firstn 648 s4), (firstn 56 s5), (zjunks 13 s6).
  split; [exact R1|]. split; [rewrite <- band_of_zcells by apply zjunks_length; replace (A + 80) with (A + Z.of_nat 80) by lia; exact R2|].
  split; [apply zjunks_length|].
  split; [replace (A + 264) with (A + Z.of_nat 264) by lia; exact R3|].
  split; [replace (A + 280) with (A + Z.of_nat 280) by lia; exact R4|].
  split; [replace (A + 520) with (A + Z.of_nat 280 + Z.of_nat 240) by lia; exact R5|].
  split; [replace (A + 1168) with (A + Z.of_nat 280 + Z.of_nat 240 + Z.of_nat 648) by lia; exact R6|].
  split; [replace (A + 1224) with (A + Z.of_nat 1224) by lia; exact R7| apply zjunks_length].
Qed.

(** c0 and the seed as target_run computes them from the config bytes (su's names; [zbyte_at] = DU/Sp/USpTac) *)
Definition t0_c0 (L : Z) (cfg : list byte) : Z := if L =? 0 then 0 else zbyte_at cfg 0.
Definition t0_seed (L : Z) (cfg : list byte) : Z := if L <? 2 then P_RNG_XOR else Z.lxor (zbyte_at cfg 1) P_RNG_XOR.

Lemma t0_c0_range : forall L cfg, 0 <= t0_c0 L cfg < 256.
Proof. intros. unfold t0_c0. destruct (L =? 0); [lia| apply zbyte_at_range]. Qed.

(** ** tr_T0: target_run's entry -> tramp_alloc_extend's entry (r2: cfgA in s6, L in s10) *)
Lemma tr_T0 : forall (Q : machine_state -> Prop) (psp lo cfgA L payA PL : Z) (cfg : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (ra gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  AddrP.img_hi + 1328 <= psp -> psp <= 2^47 -> psp mod 16 = 0 -> stk psegs m lo psp -> lo + 1328 <= psp ->
  0 < cfgA -> cfgA + L < 2^64 -> 0 <= L -> 0 <= payA < 2^64 -> 0 <= PL < 2^64 ->
  u8ro psegs m cfgA cfg -> Z.of_nat (length cfg) = L -> (cfgA + L <= lo \/ psp <= cfgA) -> mem_inv psegs m ->
  (forall (m' : word -> option byte) (scr : list byte) (zs : list Z) (hn pr : Z) (line vjunk loc : list byte) (y12 : word),
     length zs = 23%nat ->
     rw_cells psegs m' (psp - 1328) [CB 80 scr] ->
     rw_cells psegs m' (psp - 1328 + 80) (band_of (t0_band zs payA PL (t0_seed L cfg))) ->
     rw_cells psegs m' (psp - 1328 + 264) [C8 (Z_to_bv 64 hn); C8 (Z_to_bv 64 pr)] -> rw_cells psegs m' (psp - 1328 + 280) [CB 240 line] ->
     rw_cells psegs m' (psp - 1328 + 520) [CB 648 vjunk] -> rw_cells psegs m' (psp - 1328 + 1168) [CB 56 loc] ->
     rw_cells psegs m' (psp - 1328 + 1224) (saves_cells s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
     stk psegs m' lo (psp - 1328) -> u8ro psegs m' cfgA cfg ->
     munch [(psp - 1328, psp)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_T1_ENTRY) (Z_to_bv 64 (psp - 1328)) gp tp t0 t1 t2 (Z_to_bv 64 (t0_c0 L cfg)) (Z_to_bv 64 (Z.shiftr (t0_c0 L cfg) 2))
                        (Z_to_bv 64 (if L <? 3 then 0 else cfgA + 2)) (Z_to_bv 64 (if L <? 3 then 0 else L - 2)) y12 (Z_to_bv 64 PL) a4 a5 a6 a7
                        s2 s3 s4 s5 (Z_to_bv 64 cfgA) s7 s8 s9 (Z_to_bv 64 L) s11 t3 t4 t5 t6)
           F (Z_to_bv 64 P_AEF_EXTEND) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR ra (Z_to_bv 64 psp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 cfgA) (Z_to_bv 64 L) (Z_to_bv 64 payA) (Z_to_bv 64 PL) a4 a5 a6 a7
                     s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 P_TARGET_RUN) fc None m (seg_rom psegs)).
Proof.
  intros until t6. intros SP0 SPB SP16 ST LO CA0 CB0 LR PR PLR PB PLEN SEP MI K. unfold P_TARGET_RUN, P_AEF_EXTEND, P_T1_ENTRY in *.
  pose proof (munch_refl [(psp - 1328, psp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  (* addi sp,-1328 ; carve the frame and lay it out *)
  zstep. carve_frame 1328%nat ST.
  destruct (frame_recast m _ junk FR) as (scr & zs & hn & pr & line & vjunk & loc & svj & SC & BD & ZL & HN & LN & VJ & LC & SV & SVL). clear FR.
  do 14 (destruct svj as [|? svj]; [cbn in SVL; try lia|]); [| cbn in SVL; lia]. unfold zcells in SV. unfold band_of in BD.
  replace (psp + -1328 + 80) with (psp + -1248) in BD by lia. replace (psp + -1328 + 264) with (psp + -1064) in HN by lia.
  replace (psp + -1328 + 280) with (psp + -1048) in LN by lia. replace (psp + -1328 + 520) with (psp + -808) in VJ by lia.
  replace (psp + -1328 + 1168) with (psp + -160) in LC by lia. replace (psp + -1328 + 1224) with (psp + -104) in SV by lia.
  (* 13 saves ; sd a3,176 ; sd a2,168 ; mv s10,a1 ; auipc ; ld rng const ; sd 184 ; mv s6,a0 *)
  do 13 zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  assert (TAIL : forall (mA : word -> option byte) (c0v seed : Z) (y10 y11 y12 : word),
    c0v = t0_c0 L cfg -> seed = t0_seed L cfg ->
    rw_cells psegs mA (psp + -1248) (band_of (t0_band zs payA PL seed)) ->
    rw_cells psegs mA (psp + -104) [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    stk psegs mA lo (psp + -1328) -> u8ro psegs mA cfgA cfg -> munch [(psp - 1328, psp)] m mA -> wmono psegs m mA -> mem_inv psegs mA ->
    rw_cells psegs mA (psp + -1328) [CB 80 scr] -> rw_cells psegs mA (psp + -1064) [C8 (Z_to_bv 64 hn); C8 (Z_to_bv 64 pr)] ->
    rw_cells psegs mA (psp + -1048) [CB 240 line] ->
    rw_cells psegs mA (psp + -808) [CB 648 vjunk] -> rw_cells psegs mA (psp + -160) [CB 56 loc] ->
    evt psegs Q (MS (mkR ra (Z_to_bv 64 (psp + -1328)) gp tp t0 t1 t2 (Z_to_bv 64 c0v) s1 y10 y11 y12 (Z_to_bv 64 PL) a4 a5 a6 a7
                       s2 s3 s4 s5 (Z_to_bv 64 cfgA) s7 s8 s9 (Z_to_bv 64 L) s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x7c))) fc None mA (seg_rom psegs))).
  { intros mA c0v seed y10 y11 y12 -> -> BD1 SV1 ST1 PB1 MU1 WM1 MI1 SC1 HN1 LN1 VJ1 LC1.
    pose proof (t0_c0_range L cfg) as C0R.
    assert (KM : forall y12' : word,
      evt psegs Q (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_target_run + 0xa0))) (Z_to_bv 64 (psp + -1328)) gp tp t0 t1 t2 (Z_to_bv 64 (t0_c0 L cfg)) (Z_to_bv 64 (Z.shiftr (t0_c0 L cfg) 2))
                        (Z_to_bv 64 (if L <? 3 then 0 else cfgA + 2)) (Z_to_bv 64 (if L <? 3 then 0 else L - 2)) y12' (Z_to_bv 64 PL) a4 a5 a6 a7
                        s2 s3 s4 s5 (Z_to_bv 64 cfgA) s7 s8 s9 (Z_to_bv 64 L) s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrP.f_tramp_alloc_extend) fc None mA (seg_rom psegs))).
    { intros y12'. replace (psp + -1328) with (psp - 1328) by lia.
      eapply (K mA scr zs hn pr line vjunk loc y12' ZL);
        [ replace (psp - 1328) with (psp + -1328) by lia; exact SC1
        | replace (psp - 1328 + 80) with (psp + -1248) by lia; exact BD1
        | replace (psp - 1328 + 264) with (psp + -1064) by lia; exact HN1
        | replace (psp - 1328 + 280) with (psp + -1048) by lia; exact LN1
        | replace (psp - 1328 + 520) with (psp + -808) by lia; exact VJ1
        | replace (psp - 1328 + 1168) with (psp + -160) by lia; exact LC1
        | replace (psp - 1328 + 1224) with (psp + -104) by lia; unfold saves_cells; exact SV1
        | replace (psp - 1328) with (psp + -1328) by lia; exact ST1| exact PB1| exact MU1| exact WM1| exact MI1]. }
    (* li a0,3 ; srli s1,c0,2 ; bltu L,3 *)
    zstep. zstep. zstep.
    destruct (Z.ltb_spec L 3) as [L3|L3].
    - br_t Br. clear Br. (* li a0,0 ; li a1,0 ; jal *) zstep. zstep. zstep. apply KM.
    - br_f Br. clear Br. (* addi a0,s6,2 ; addi a1,L,-2 ; j ; jal *) zstep. zstep. zstep. zstep.
      replace (L + -2) with (L - 2) by lia. apply KM. }
  (* beqz L *)
  zstep.
  destruct (Z.eq_dec L 0) as [L0|L0].
  - br_t Br. clear Br. (* +0x78: li s0,0 ; then +0x7c *) zstep.
    eapply (TAIL _ 0 P_RNG_XOR); [unfold t0_c0; rewrite (proj2 (Z.eqb_eq _ _) L0); reflexivity| unfold t0_seed; rewrite (proj2 (Z.ltb_lt L 2) ltac:(lia)); reflexivity
      | unfold band_of, t0_band, P_RNG_XOR; cbn [nth]; exact BD| exact SV| exact ST| exact PB| exact MU| exact WM| exact MI| exact SC| exact HN| exact LN| exact VJ| exact LC].
  - br_f Br. clear Br.
    (* lbu c0 *)
    destruct (nth_error_in cfg 0 ltac:(lia) ltac:(lia)) as (b0 & NB0 & ZB0).
    pose proof (u8ro_read psegs _ cfgA cfg 0 b0 (wa (cfgA + 0)) PB NB0 ltac:(lia) eq_refl) as RD0.
    replace (wa (cfgA + 0)) with (wa cfgA) in RD0 by (f_equal; lia).
    zstep.
    (* li 1 ; beq L,1 *)
    zstep. zstep.
    destruct (Z.eq_dec L 1) as [L1|L1].
    + br_t Br. clear Br.
      eapply (TAIL _ (bv_unsigned b0) P_RNG_XOR); [unfold t0_c0; rewrite (proj2 (Z.eqb_neq _ _) L0), ZB0; reflexivity| unfold t0_seed; rewrite (proj2 (Z.ltb_lt L 2) ltac:(lia)); reflexivity
        | unfold band_of, t0_band, P_RNG_XOR; cbn [nth]; exact BD| exact SV| exact ST| exact PB| exact MU| exact WM| exact MI| exact SC| exact HN| exact LN| exact VJ| exact LC].
    + br_f Br. clear Br.
      (* lbu c1 ; ld const ; xor ; sd 184 ; j *)
      destruct (nth_error_in cfg 1 ltac:(lia) ltac:(lia)) as (b1 & NB1 & ZB1).
      pose proof (u8ro_read psegs _ cfgA cfg 1 b1 (wa (cfgA + 1)) PB NB1 ltac:(lia) eq_refl) as RD1.
      zstep. zstep. zstep. zstep. zstep.
      eapply (TAIL _ (bv_unsigned b0) (Z.lxor (bv_unsigned b1) P_RNG_XOR));
        [unfold t0_c0; rewrite (proj2 (Z.eqb_neq _ _) L0), ZB0; reflexivity| unfold t0_seed; rewrite (proj2 (Z.ltb_ge L 2) ltac:(lia)), ZB1; reflexivity
        | unfold band_of, t0_band, P_RNG_XOR; cbn [nth]; exact BD| exact SV| exact ST| exact PB| exact MU| exact WM| exact MI| exact SC| exact HN| exact LN| exact VJ| exact LC].
Qed.

(* ===================================================================== *)
(** ** tr_T1: +0xa0 (tramp_alloc_extend's return) -> +0x1a0 (the repeat head) *)
(* ===================================================================== *)

(** the run inputs the band is a function of from here on (Tr2/PSpFrame.pconst): pay / pay_len / seed are band words 11 12 13 (tr_T0 wrote them) *)
Definition t1_k (c0 cfgA L : Z) (zs : list Z) : pconst := PCONST c0 cfgA L (nth 11 zs 0) (nth 12 zs 0) (nth 13 zs 0).

(** the common tail from +0xcc (after the [dsl_alloc_armed] test): s0 = c0 & 3, s1 = c0 >> 2, a1 = (c0>>2)&6, a2 = 1024, s8 = PDSL_STATICS;
    band word 14 (c0 & 3) already stored *)
Lemma tr_T1_tail : forall (Q : machine_state -> Prop) (SPF c0 cfgA L hn pr : Z) (zs : list Z) (stc : list cell)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x25 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SPF -> SPF + 1328 <= 2^64 -> SPF mod 16 = 0 -> 0 <= c0 < 256 -> 0 <= cfgA < 2^64 -> 0 <= L < 2^64 ->
  nth 14 zs 0 = Z.land c0 3 ->
  rw_cells psegs m (SPF + 80) (band_of zs) ->
  rw_cells psegs m (SPF + 264) [C8 (Z_to_bv 64 hn); C8 (Z_to_bv 64 pr)] ->
  rw_cells psegs m PDSL_STATICS stc -> cells_size stc = 88%nat ->
  stdout_ptr_cells m -> mem_inv psegs m ->
  (forall (m' : word -> option byte) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 : word),
     rw_cells psegs m' (SPF + 80) (const_cells (t1_k c0 cfgA L zs) 0 (nth 17 zs 0)) ->
     rw_cells psegs m' (SPF + 264) [C8 (Z_to_bv 64 hn); C8 (Z_to_bv 64 P_FNV_PRIME)] ->
     rw_cells psegs m' PDSL_STATICS stc ->
     stdout_ptr_cells m' ->
     munch [(SPF + 80, SPF + 280)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 y5 y6 y7 (Z_to_bv 64 (Z.land c0 3)) (Z_to_bv 64 0x4010) (Z_to_bv 64 0)
                y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 0x2010) x19
                (Z_to_bv 64 (SPF + 712)) (Z_to_bv 64 1) (Z_to_bv 64 cfgA) (Z_to_bv 64 (SPF + 1096)) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 P_FNV_BASIS)
                (Z_to_bv 64 L) (Z_to_bv 64 255) x28 x29 x30 x31)
           F (Z_to_bv 64 P_REPEAT_HEAD) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 (Z_to_bv 64 (Z.land c0 3)) (Z_to_bv 64 (Z.shiftr c0 2)) x10 (Z_to_bv 64 (Z.land (Z.shiftr c0 2) 6)) (Z_to_bv 64 1024)
                       x13 x14 x15 x16 x17 x18 x19 x20 x21 (Z_to_bv 64 cfgA) x23 (Z_to_bv 64 PDSL_STATICS) x25 (Z_to_bv 64 L) x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 (addr! (AddrP.f_target_run + 0xcc))) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB SP16 C0 CA LR Z14 BD HN ST STS SO MI K.
  pose proof (munch_refl [(SPF + 80, SPF + 280)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  destruct SO as [GOT SOP]. unfold PGOT_STDOUT, PSTDOUT_CONST, MallocRep.wz in GOT, SOP. unfold PDSL_STATICS, P_REPEAT_HEAD in *.
  unfold band_of in BD.
  (* sd 0,88 ; li a0,0 ; ld a3,192 ; addi ; sd 160 ; andi s1,1 ; sd 152 ; sll *)
  zstep. zstep. rewrite Z14 in BD. zstep. zstep. zstep. zstep. zstep. zstep.
  first [ rewrite (Z.mod_small (Z.land (Z.shiftr c0 2) 6) 64) by (pose proof (cfg_scale2_cases c0 C0) as CC; unfold cfg_scale2 in CC; lia)
        | replace (Z.land (Z.land (Z.shiftr c0 2) 6) 63) with (Z.land (Z.shiftr c0 2) 6)
            by (pose proof (cfg_scale2_cases c0 C0) as CC; unfold cfg_scale2 in CC; destruct CC as [E|[E|[E|E]]]; rewrite E; reflexivity) ].
  change (Z.shiftl 1024 (Z.land (Z.shiftr c0 2) 6)) with (cfg_step_max c0).
  (* sd 144 *)
  zstep.
  (* lui a1 ; lui a2 ; auipc a3 ; li s5 ; lui a4 a5 a6 ; addi s4 ; auipc a7 ; addi s7 ; lui t0 t1 ; auipc t2 *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  (* addiw a1 ; sd 232 ; addiw ; sd 200 ; ld s9 basis ; slli ; addiw a4 ; sd 136 ; addiw s1 ; addiw s2 ; ld a3 GOT *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  (* addiw t0 ; sd 112 ; addiw a2 ; sd 248 ; addiw t1 ; sd 104 ; addi a2 ; sd 240 ; addi a1 prime ; sd 272 ; ld a1 stdout ; sd 96 ;
     addi a1 ihdr ; sd 224 *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  (* li s11 ; sd s10,80 ; sd s6,208 ; sd s8,256 ; sd s1,128 ; sd s2,120 *)
  zstep. zstep. zstep. zstep. zstep. zstep.
  eapply K; [ | | exact ST| split; [exact GOT| exact SOP]| exact MU| exact WM| exact MI].
  - unfold const_cells, t1_k, cfg_repeats, cfg_terse, ZCAP_4010, ZCAP_2010, ZCAP_80, ZCAP_8010, ZCAP_CMP, P_IHDR, PDSL_STATICS, P_FMT_SHORT.
    cbn [pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed]. exact BD.
  - unfold P_FNV_PRIME. exact HN.
Qed.

(** the band with word 14 := c0 & 3 *)
Definition t1_band (zs : list Z) (c0 : Z) : list Z :=
  [nth 0 zs 0; nth 1 zs 0; nth 2 zs 0; nth 3 zs 0; nth 4 zs 0; nth 5 zs 0; nth 6 zs 0; nth 7 zs 0; nth 8 zs 0; nth 9 zs 0; nth 10 zs 0;
   nth 11 zs 0; nth 12 zs 0; nth 13 zs 0; Z.land c0 3; nth 15 zs 0; nth 16 zs 0; nth 17 zs 0; nth 18 zs 0; nth 19 zs 0; nth 20 zs 0; nth 21 zs 0;
   nth 22 zs 0].

Lemma tr_T1 : forall (Q : machine_state -> Prop) (SPF c0 cfgA L hn pr : Z) (zs : list Z) (armed far scin scout scdict scwin : Z) (pad1 pad2 ihdr : list byte)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SPF -> SPF + 1328 <= 2^64 -> SPF mod 16 = 0 -> 0 <= c0 < 256 -> 0 <= cfgA < 2^64 -> 0 <= L < 2^64 -> 0 <= armed < 256 -> 0 <= far < 256 ->
  length pad1 = 3%nat -> length pad2 = 3%nat -> length ihdr = 48%nat ->
  rw_cells psegs m (SPF + 80) (band_of zs) ->
  rw_cells psegs m (SPF + 264) [C8 (Z_to_bv 64 hn); C8 (Z_to_bv 64 pr)] ->
  rw_cells psegs m PDSL_STATICS (statics_cells armed far pad1 pad2 scin scout scdict scwin ihdr) ->
  stdout_ptr_cells m -> mem_inv psegs m ->
  (forall (m' : word -> option byte) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 : word),
     rw_cells psegs m' (SPF + 80) (const_cells (t1_k c0 cfgA L zs) 0 (nth 17 zs 0)) ->
     rw_cells psegs m' (SPF + 264) [C8 (Z_to_bv 64 hn); C8 (Z_to_bv 64 P_FNV_PRIME)] ->
     rw_cells psegs m' PDSL_STATICS (statics_cells (if armed =? 0 then armed else 0) (if armed =? 0 then far else 1) pad1 pad2 scin scout scdict scwin ihdr) ->
     stdout_ptr_cells m' ->
     munch [(SPF + 80, SPF + 280); (PDSL_STATICS, PDSL_STATICS + 8)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 y5 y6 y7 (Z_to_bv 64 (Z.land c0 3)) (Z_to_bv 64 0x4010) (Z_to_bv 64 0)
                y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 0x2010) x19
                (Z_to_bv 64 (SPF + 712)) (Z_to_bv 64 1) (Z_to_bv 64 cfgA) (Z_to_bv 64 (SPF + 1096)) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 P_FNV_BASIS)
                (Z_to_bv 64 L) (Z_to_bv 64 255) x28 x29 x30 x31)
           F (Z_to_bv 64 P_REPEAT_HEAD) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 (Z_to_bv 64 c0) (Z_to_bv 64 (Z.shiftr c0 2)) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
                       x20 x21 (Z_to_bv 64 cfgA) x23 x24 x25 (Z_to_bv 64 L) x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_T1_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB SP16 C0 CA LR AR FR L1 L2 L3 BD HN ST SO MI K.
  pose proof (munch_refl [(SPF + 80, SPF + 280); (PDSL_STATICS, PDSL_STATICS + 8)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof SO as [GOT SOP]. unfold PGOT_STDOUT, PSTDOUT_CONST, MallocRep.wz in GOT, SOP. unfold PDSL_STATICS, P_T1_ENTRY in *.
  unfold band_of in BD. unfold statics_cells in ST.
  (* auipc ; addi s8 ; lbu armed ; andi c0&3 ; sd 192 ; andi a1 ; li 1024 ; beqz armed *)
  zstep. zstep. zstep. cbv beta. rewrite (unsigned_lit8 armed) by lia. zstep. zstep. zstep. zstep. zstep.
  destruct (Z.eqb_spec armed 0) as [A0|A1].
  - br_t B. clear B. subst armed.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
      eapply (tr_T1_tail Q SPF c0 cfgA L hn pr (t1_band zs c0) _ mx) end;
      [lia| lia| lia| lia| lia| lia| reflexivity| unfold band_of, t1_band; cbn [nth]; exact BD| exact HN| exact ST| reflexivity| split; assumption| exact MI|].
    intros m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 BD' HN' ST' SO' MU' WM' MI'.
    eapply K; [unfold t1_k, t1_band in *; cbn [nth] in *; exact BD'| exact HN'| exact ST'| exact SO'| | eapply wmono_trans; [exact WM| exact WM']| exact MI'].
    eapply munch_trans; [exact MU|]. eapply munch_weaken; [| exact MU']. unfold sub_fp; cbn [outside]; intros; lia.
  - br_f B. clear B.
    (* li a0,1 ; sb 0,0(s8) ; sb a0,4(s8) *)
    zstep. zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
      eapply (tr_T1_tail Q SPF c0 cfgA L hn pr (t1_band zs c0) _ mx) end;
      [lia| lia| lia| lia| lia| lia| reflexivity| unfold band_of, t1_band; cbn [nth]; exact BD| exact HN| exact ST| reflexivity| split; assumption| exact MI|].
    intros m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 BD' HN' ST' SO' MU' WM' MI'.
    replace (armed =? 0) with false in K by (symmetry; apply Z.eqb_neq; exact A1).
    eapply K; [unfold t1_k, t1_band in *; cbn [nth] in *; exact BD'| exact HN'| exact ST'| exact SO'| | eapply wmono_trans; [exact WM| exact WM']| exact MI'].
    eapply munch_trans; [exact MU|]. eapply munch_weaken; [| exact MU']. unfold sub_fp; cbn [outside]; intros; lia.
Qed.
