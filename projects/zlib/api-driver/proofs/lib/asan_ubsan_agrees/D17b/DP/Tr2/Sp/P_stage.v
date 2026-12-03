
(*                        (api r2          PLAIN, lps         ; for       , piece stage_siteP_stmt_r2): D17b/DP/Tr2/Sp/P_stage.v = the 11-15 D17b/DP/Sp/P_stage.v (the machine contract of stage_bytes) with the imports retargeted (Tr2/PSpFrame, Tr2/Sp twins,    ). The r2 plain stage_bytes+0x0..+0x13c has the 11-15 cut points (+0x68 hget path, +0x9c fill path, +0xc4..+0xf8 fill loop, +0xfc take path, +0x118 copy, +0x124 epilogue). Changes: dsl_hget's contract is the PROVED tr_hget of       's r2 P_mut_lib (        , the one copy), as in 11-15, so the closed contracts have no premise; P_STAGE_BYTES / STAGE_DEPTHP come from       's Tr2.Sites.stage_consts_r2;      the slow arithmetic side goals are asserted first, each by lia over the facts it needs. *)
(* mmap-port             plain stage_bytes(V, dst, cap, kind) on b021314 (frame 48, the choice byte inline, dsl_hget / dsl_take /
   dsl_u16 calls, the xorshift fill inline, memcpy), the P twin of                fill_src / take_src / stage_res and the
   pre / prog / len lemmas are H_stage's (image-free; candidates for the image-free module). Depth 80 (own 48 + dsl_take's 32;
   dsl_hget, dsl_u16 and memcpy are leaves). Part of the plain stage_bytes site (claimed       ). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg F_memcpy.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.   (*              the r2 frame (exports VmCells, USpTac) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_u16_u64 P_aflag PA_mut P_mut_lib P_trM27L P_take.   (*                     twins (   ); P_mut_lib =       's r2 twin          (the one copy; it proves tr_hget) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import stage_consts_r2.   (*              the stage constants (      , one copy),     root *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(*              P_STAGE_BYTES (= AddrP.f_stage_bytes) and STAGE_DEPTHP (= 80) are       's Tr2.Sites.stage_consts_r2 (one copy) *)
(** own frame 48 + dsl_take's 32 (dsl_hget, dsl_u16, memcpy: leaves): STAGE_DEPTHP *)
Definition P_SFILL_LOOP : Z := (addr! (AddrP.f_stage_bytes + 0xc4)).
Definition P_SFILL_DONE : Z := (addr! (AddrP.f_stage_bytes + 0xf8)).

(*              land_ones64' is P_mut_lib's (      's r2 twin), as in 11-15 *)

Lemma bytes_at_firstnP :forall m A bs n, bytes_at psegs m A bs -> bytes_at psegs m A (firstn n bs).
Proof.
  intros m A bs n H. rewrite <- (firstn_skipn n bs) in H. apply (proj1 (bytes_at_app _ _ _ _ _)) in H. destruct H as [H _]. exact H.
Qed.
Lemma bytes_at_skipnP : forall m A bs n, bytes_at psegs m A bs -> bytes_at psegs m (A + Z.of_nat (Nat.min n (length bs))) (skipn n bs).
Proof.
  intros m A bs n H. rewrite <- (firstn_skipn n bs) in H. apply (proj1 (bytes_at_app _ _ _ _ _)) in H. destruct H as [_ H].
  rewrite length_firstn in H. exact H.
Qed.

Lemma set_pc_same : forall v, set_pc v (mv_pc v) = v.
Proof. intros v. destruct v; reflexivity. Qed.
Lemma set_rng_wfP : forall v x, vmc_wf v -> 0 <= x < 2^64 -> vmc_wf (set_rng v x).
Proof. intros v x WF Hx. destruct WF; split; cbn; try assumption. Qed.

(** [slli 48 ; srli 48] of a 16-bit value, as the stepper renders it *)
Lemma land16_small : forall v, 0 <= v < 65536 -> Z.land v 65535 = v.
Proof. intros v Hv. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.

(** eight junk bytes as one word cell *)
Lemma Z_to_le_bytes_of_le : forall bs : list byte, Z_to_le_bytes (length bs) (bytes_le_to_Z bs) = bs.
Proof.
  induction bs as [|b bs IH]; [reflexivity|]. cbn [length Z_to_le_bytes bytes_le_to_Z].
  pose proof (bv_unsigned_in_range 8 b) as Hb. change (bv_modulus 8) with 256 in Hb.
  pose proof (bytes_le_to_Z_nonneg bs) as N0.
  f_equal.
  - apply bv_eq. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with (2^8).
    apply Z.bits_inj'. intros k Hk. rewrite <- Z.land_ones by lia. rewrite Z.land_spec, Z.lor_spec, Z.shiftl_spec by lia.
    destruct (Z.ltb_spec k 8).
    + rewrite Z.ones_spec_low by lia. rewrite (Z.testbit_neg_r _ (k - 8)) by lia. rewrite orb_false_r, andb_true_r. reflexivity.
    + rewrite (Z.ones_spec_high 8 k) by lia. rewrite andb_false_r.
      rewrite <- (Z.mod_small (bv_unsigned b) (2^8)) by lia. rewrite <- Z.land_ones by lia. rewrite Z.land_spec, (Z.ones_spec_high 8 k) by lia.
      rewrite andb_false_r. reflexivity.
  - replace (Z.shiftr (Z.lor (bv_unsigned b) (Z.shiftl (bytes_le_to_Z bs) 8)) 8) with (bytes_le_to_Z bs); [exact IH|].
    rewrite Z.shiftr_lor. rewrite Z.shiftr_shiftl_l by lia. rewrite Z.sub_diag, Z.shiftl_0_r.
    rewrite Z.shiftr_div_pow2 by lia. rewrite Z.div_small by lia. rewrite Z.lor_0_l. reflexivity.
Qed.

Lemma rw_cells_CB8_C8 : forall m A bs, rw_cells psegs m A [CB 8 bs] -> rw_cells psegs m A [C8 (le_bytes_to_word bs)].
Proof.
  intros m A bs H. pose proof H as [[Hwf _] _]. cbn in Hwf. destruct Hwf as [HL _].
  eapply rw_cells_recast; [exact H| cbn; split; exact I| | reflexivity].
  cbn [cells_bytes cbytes]. rewrite !app_nil_r. unfold le8, word_to_le_bytes, le_bytes_to_word.
  rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64).
  rewrite Z_to_le_bytes_mod by lia. rewrite <- HL at 1. apply Z_to_le_bytes_of_le.
Qed.

(** memcpy over Z-valued argument registers (H_stage's memcpy_specZ, on plain) *)
Definition memcpy_postZP (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (D S n : Z) (src : list byte) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : word -> option byte),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(D, D + n)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ rw_cells psegs m' D [CB (Z.to_nat n) src] /\ bytes_at psegs m' S src.

Lemma memcpy_specZP : forall (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (D S n : Z) (m : word -> option byte) (src junk : list byte),
  bytes_at psegs m S src -> Z.of_nat (length src) = n ->
  rw_cells psegs m D [CB (Z.to_nat n) junk] -> (S + n <= D \/ D + n <= S) -> S < 2^64 -> D < 2^64 -> n < 2^64 ->
  mem_inv psegs m ->
  evt psegs (memcpy_postZP ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc D S n src m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 S) (Z_to_bv 64 n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_memcpy) fc None m (seg_rom psegs)).
Proof.
  intros until junk. intros SRC LEN DST SEP SB DB NB MI.
  pose proof (bytes_at_bound _ _ _ _ SRC) as B1. pose proof (rw_cells_bound _ _ _ _ DST) as B2. cbn [cells_size csize Nat.add] in B2.
  eapply evt_mono.
  { eapply (memcpy_spec ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 S) (Z_to_bv 64 n)) with (junk := junk);
      rewrite ?unsigned_lit by lia; [exact SRC | lia | exact DST | exact SEP | exact MI]. }
  cbv beta. intros ms' PO. destruct PO as (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & m' & -> & MU & WM & MI' & DC & SC).
  assert (Hn : 0 <= n < 2^64) by lia. assert (HD : 0 <= D < 2^64) by lia. assert (HS0 : 0 <= S < 2^64) by lia.
  rewrite (unsigned_lit n Hn) in MU, DC. rewrite (unsigned_lit D HD) in MU, DC. rewrite (unsigned_lit S HS0) in SC.
  unfold memcpy_postZP. do 15 eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI'|]. split; [exact DC| exact SC].
Qed.

(** the inline fill +0xc4 .. +0xf4: rng = xorshift(V.rng) ; V.rng = rng ; *s1++ = (byte)(rng * lo32(rand_mult) >> 24) until s1 = a0 *)
Lemma tr_sfill_loop : forall (k : nat) (Q : machine_state -> Prop) (vA D j n : Z) (bs : list byte) (v : vmc) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 < vA -> vA + VSIZE <= 2^64 -> VAT psegs m vA v -> vmc_wf v -> mem_inv psegs m ->
  rw_cells psegs m D [CB (length bs) bs] -> 0 < D -> Z.of_nat (length bs) = n -> D + n < 2^64 -> (D + n <= vA \/ vA + VSIZE <= D) ->
  0 <= j < n -> Z.of_nat k = n - j ->
  (forall (m' : word -> option byte) (y12 y13 : word),
     let '(bs', x') := fillw k j (mv_rng v) bs in
     VAT psegs m' vA (set_rng v x') -> rw_cells psegs m' D [CB (length bs) bs'] ->
     munch [(D, D + n); (vA + 168, vA + 176)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 n) (Z_to_bv 64 (D + n)) (Z_to_bv 64 (D + n)) (Z_to_bv 64 1332534557) y12 y13
                      x14 x15 x16 x17 (Z_to_bv 64 vA) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 P_SFILL_DONE) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 n) (Z_to_bv 64 (D + j)) (Z_to_bv 64 (D + n)) (Z_to_bv 64 1332534557) x12 x13
                   x14 x15 x16 x17 (Z_to_bv 64 vA) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_SFILL_LOOP) fc None m (seg_rom psegs)).
Proof.
  induction k as [|k IH]; intros until x31; intros VP VB V WF MI BS D0 LN DHI SEP JR KE K; [lia|].
  unfold P_SFILL_LOOP, P_SFILL_DONE in *. unfold VSIZE in *.
  pose proof (wf_rng v WF) as RR. unfold zu64 in RR.
  pose proof (munch_refl [(D, D + n); (vA + 168, vA + 176)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  destruct SEP as [SEP|SEP].
  all: vat_open V.
  (* ld rng ; srli ; xor ; slli ; xor ; srli ; xor *)
  all: zstep; zstep; zstep; zstep; zstep; zstep; zstep; rewrite xs_eq.
  all: pose proof (xorshift_next_range (mv_rng v) RR) as XR; set (x' := DslState.xorshift_next (mv_rng v)) in *.
  (* sd rng ; mul ; srli *)
  all: zstep; zstep; zstep.
  all: change (Z.shiftr (Z.land (x' * 1332534557) 18446744073709551615) 24) with (mbyte x').
  all: assert (MBR : 0 <= mbyte x' < 2^64)
         by (unfold mbyte; rewrite land_ones64'; rewrite Z.shiftr_div_pow2 by lia; pose proof (Z.mod_pos_bound (x' * 1332534557) (2^64) ltac:(lia));
             split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
  (* sb byte -> D + j : a symbolic-index store into the block *)
  all: pose proof (u8arr_of_rw_cells _ _ _ _ _ BS) as DA.
  all: pose proof (u8arr_store_ok psegs _ _ _ j (wa (D + j)) DA ltac:(lia) ltac:(f_equal; lia)) as SOK.
  all: zstep; rewrite ?le1_lit by lia.
  all: pose proof (u8arr_write psegs _ _ _ j (Z_to_bv 8 (mbyte x')) DA ltac:(lia)) as DA2; clear DA BS; store_done.
  all: pose proof (rw_cells_of_u8arr _ _ _ _ DA2) as BS; rewrite upd_length in BS; clear DA2.
  (* addi s1 ; bne s1, a0 *)
  all: zstep; zstep.
  all: destruct (Z.eq_dec (j + 1) n) as [EJ|NJ].
  1,3: br_f Br; clear Br; assert (k = 0%nat) by lia; subst k; cbn [fillw] in K; replace (D + j + 1) with (D + n) by lia;
       eapply K; [unfold set_rng; vat_close; exact V| exact BS| exact MU| exact WM| exact MI].
  all: br_t Br; clear Br; replace (D + j + 1) with (D + (j + 1)) by lia.
  all: eapply (IH Q vA D (j + 1) n (upd bs (Z.to_nat j) (Z_to_bv 8 (mbyte x'))) (set_rng v x')); try first [exact MI| lia].
  all: try (unfold set_rng; vat_close; exact V).
  all: try (destruct WF; split; cbn; try assumption; unfold zu64; lia).
  all: try (rewrite upd_length; first [exact BS| lia]).
  all: intros m' y12 y13; cbn [fillw] in K; fold x' in K; specialize (K m' y12 y13); cbn [mv_rng set_rng].
  all: destruct (fillw k (j + 1) x' (upd bs (Z.to_nat j) (Z_to_bv 8 (mbyte x')))) as [bs' x''] eqn:EF.
  all: rewrite upd_length; intros V' BS' MU' WM' MI'; eapply K; [| exact BS'| | | exact MI'].
  all: try (unfold set_rng in V' |- *; vmcbn_in V'; exact V').
  all: try (eapply munch_trans; [exact MU| exact MU']).
  all: try (eapply wmono_trans; [exact WM| exact WM']).
Qed.

(* ================================================================= *)
(** ** the pure result (H_stage's, verbatim) *)
(* ================================================================= *)
Definition fill_src (vc : vmc) (payload : list byte) (cap : Z) : list byte * vmc :=
  let n := (u16_val vc payload) mod (cap + 1) in
  let vc' := set_pc vc (u16_pc vc payload) in
  if n =? 0 then ([], vc') else (map (Z_to_bv 8) (fb_list (Z.to_nat n) (mv_rng vc')), set_rng vc' (fb_last (Z.to_nat n) (mv_rng vc'))).

Definition take_src (vc : vmc) (payload : list byte) (cap : Z) : list byte * vmc :=
  (firstn (Z.to_nat (take_w vc payload cap)) (skipn (Z.to_nat (u16_pc vc payload)) payload), take_vmc vc payload cap).

Definition stage_res (v : vmc) (payload : list byte) (cap kind : Z) (hsrc : list byte) : list byte * vmc :=
  let pick := (u8_val v payload) mod 3 in
  let v1 := set_pc v (u8_pc v) in
  if pick =? 1 then take_src v1 payload cap
  else if pick =? 2 then fill_src v1 payload cap
  else
    let v2 := set_pc v1 (u8_pc v1) in
    match hget_res v1 payload kind with
    | Some (_, p, n) => if p =? 0 then fill_src v2 payload cap else (firstn (Z.to_nat (Z.min n cap)) hsrc, v2)
    | None => fill_src v2 payload cap
    end.

Section Proof.
  Variables (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
            (F : bvmap 5 word) (fc : bv 32) (sp vA D : Z) (v : vmc) (payload : list byte) (cap kind lo : Z) (junk : list byte)
            (hsrc : list byte) (m : word -> option byte).
  Hypothesis PRE : u8_pre vA v payload.
  Hypothesis HK : 0 <= kind < 2^31.
  (*              dsl_hget's contract is the PROVED P_mut_lib.tr_hget (      's r2 twin), as in 11-15: no premise *)
  Hypothesis HC : 1 <= cap <= 65535.
  Hypothesis SP8 : sp mod 8 = 0.
  Hypothesis LO : lo + STAGE_DEPTHP <= sp.
  Hypothesis LOI : AddrP.img_hi <= lo.
  Hypothesis SEPV : sp <= vA.
  Hypothesis SEPP : mv_prog v + mv_prog_len v <= lo.
  Hypothesis D0 : 0 < D.
  Hypothesis DHI : D + cap < 2^64.
  Hypothesis DSV : D + cap <= vA \/ vA + VSIZE <= D.
  Hypothesis DSS : D + cap <= lo \/ sp <= D.
  Hypothesis DSP : D + cap <= mv_prog v \/ mv_prog v + mv_prog_len v <= D.
  Definition P_stageW : list (Z * Z) := [(vA + 16, vA + 24); (vA + 168, vA + 176); (D, D + cap); (sp - 80, sp)].

  (** the post: a0 = the count, [staged] at dst followed by the rest of the buffer, V = [vf] *)
  Definition P_stage_post (staged : list byte) (vf : vmc) : machine_state -> Prop :=
    fun ms' => exists (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (junk' : list byte) (m' : word -> option byte),
      ms' = MS (mkR x1 (Z_to_bv 64 sp) x3 x4 y5 y6 y7 x8 x9 (Z_to_bv 64 (Z.of_nat (length staged))) y11 y12 y13 y14 y15 y16 y17 x18 x19 x20
                   x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
               F (ret_pc x1) fc None m' (seg_rom psegs)
      /\ munch P_stageW m m' /\ wmono psegs m m' /\ mem_inv psegs m'
      /\ VAT psegs m' vA vf /\ u8ro psegs m' (mv_prog v) payload /\ stk psegs m' lo sp
      /\ rw_cells psegs m' D [CB (length staged) staged; CB (Z.to_nat cap - length staged) junk'].

  (** *** the epilogue +0x124: a0 = s0 ; reload ; release ; ret *)
  Lemma stageP_epilogue : forall (staged junk' : list byte) (vf : vmc) (mc : word -> option byte) (c0 : list byte)
      (y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 : word),
    VAT psegs mc vA vf -> u8ro psegs mc (mv_prog v) payload -> mem_inv psegs mc -> stk psegs mc lo (sp + -48) ->
    rw_cells psegs mc (sp + -48) [CB 16 c0; C8 x18; C8 x9; C8 x8; C8 x1] ->
    rw_cells psegs mc D [CB (length staged) staged; CB (Z.to_nat cap - length staged) junk'] ->
    munch P_stageW m mc -> wmono psegs m mc ->
    evt psegs (P_stage_post staged vf)
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) x3 x4 y5 y6 y7 (Z_to_bv 64 (Z.of_nat (length staged))) y9 y10 y11 y12 y13 y14 y15 y16 y17
               y18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (Z_to_bv 64 (addr! (AddrP.f_stage_bytes + 0x124))) fc None mc (seg_rom psegs)).
  Proof.
    intros until y31. intros V PB MI ST FR DCf MU WM. unfold P_stageW, STAGE_DEPTHP in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : sp + -48 <= 2^64) by (destruct ST as (? & ? & _); assumption).
    zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep.
    apply evt_done. unfold P_stage_post. do 16 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
    split; [exact V|]. split; [exact PB|]. split; [exact ST| exact DCf].
  Qed.

  (** *** the copy tail +0x118: a0 = dst ; a2 = k ; jal memcpy ; epilogue — [src] (k bytes at S) lands at dst *)
  Lemma stageP_copy : forall (src junkc : list byte) (k S : Z) (vf : vmc) (mc : word -> option byte) (c0 : list byte)
      (y1 y5 y6 y7 y10 y12 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 : word),
    VAT psegs mc vA vf -> u8ro psegs mc (mv_prog v) payload -> mem_inv psegs mc -> stk psegs mc lo (sp + -48) ->
    rw_cells psegs mc (sp + -48) [CB 16 c0; C8 x18; C8 x9; C8 x8; C8 x1] ->
    rw_cells psegs mc D [CB (Z.to_nat cap) junkc] ->
    bytes_at psegs mc S src -> Z.of_nat (length src) = k -> 0 <= k <= cap ->
    (S + k <= D \/ D + cap <= S) -> S < 2^64 ->
    munch P_stageW m mc -> wmono psegs m mc ->
    evt psegs (P_stage_post src vf)
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) x3 x4 y5 y6 y7 (Z_to_bv 64 k) (Z_to_bv 64 D) y10 (Z_to_bv 64 S) y12 y13 y14 y15 y16 y17
               y18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (Z_to_bv 64 (addr! (AddrP.f_stage_bytes + 0x118))) fc None mc (seg_rom psegs)).
  Proof.
    intros until y31. intros V PB MI ST FR DC SRC LEN HKc SEPc SB MU WM. unfold P_stageW, STAGE_DEPTHP in *.
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB. pose proof (rw_cells_bound _ _ _ _ DC) as DB. cbn [cells_size csize Nat.add] in DB.
    (* split dst at k *)
    pose proof (rw_cells_split_CB psegs mc D [] (Z.to_nat cap) junkc [] [Z.to_nat k; (Z.to_nat cap - Z.to_nat k)%nat] DC ltac:(cbn [sum_nat]; lia)) as DC2.
    cbn [mk_CB_cells app] in DC2. clear DC.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) DC2) as [DClo DChi]. cbn [cells_size csize Nat.add] in DChi. clear DC2.
    replace (D + Z.of_nat (Z.to_nat k + 0)) with (D + k) in DChi by lia.
    zstep. zstep. zstep. vat_open V.
    call (memcpy_specZP (Z_to_bv 64 (addr! (AddrP.f_stage_bytes + 0x124))) (Z_to_bv 64 (sp + -48)) x3 x4 y5 y6 y7 (Z_to_bv 64 k) (Z_to_bv 64 D)
            y13 y14 y15 y16 y17 y18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31 F fc D S k mc src).
    all: lazymatch goal with |- evt _ _ _ => idtac | _ => first [exact SRC | exact LEN | exact DClo | exact SB | exact MI | lia] end.
    rename MI0 into MI. rename PC into DCn. clear POST.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
      assert (DCf : rw_cells psegs mx D [CB (length src) src; CB (Z.to_nat cap - length src) (firstn (Z.to_nat cap - Z.to_nat k) (skipn (Z.to_nat k) junkc))]) end.
    { apply (proj2 (rw_cells_app psegs _ _ [_] _)). split; [replace (length src) with (Z.to_nat k) by lia; exact DCn|].
      cbn [cells_size csize Nat.add]. replace (D + Z.of_nat (length src + 0)) with (D + k) by lia.
      replace (Z.to_nat cap - length src)%nat with (Z.to_nat cap - Z.to_nat k)%nat by lia. exact DChi. }
    replace (Z_to_bv 64 k) with (Z_to_bv 64 (Z.of_nat (length src))) by (f_equal; lia).
    eapply stageP_epilogue; eassumption.
  Qed.

  (** *** the filler path +0x9c from any record [vc] over the same program: u16, [mod (cap + 1)], the inline fill *)
  Lemma stageP_fill_path : forall (vc : vmc) (mc : word -> option byte) (junkc c0 : list byte)
      (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    u8_pre vA vc payload -> mv_prog vc = mv_prog v -> mv_prog_len vc = mv_prog_len v ->
    VAT psegs mc vA vc -> u8ro psegs mc (mv_prog v) payload -> mem_inv psegs mc -> stk psegs mc lo (sp + -48) ->
    rw_cells psegs mc (sp + -48) [CB 16 c0; C8 x18; C8 x9; C8 x8; C8 x1] ->
    rw_cells psegs mc D [CB (Z.to_nat cap) junkc] ->
    munch P_stageW m mc -> wmono psegs m mc ->
    evt psegs (P_stage_post (fst (fill_src vc payload cap)) (snd (fill_src vc payload cap)))
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) x3 x4 y5 y6 y7 (Z_to_bv 64 cap) (Z_to_bv 64 D) y10 y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 vA) x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (Z_to_bv 64 (addr! (AddrP.f_stage_bytes + 0x9c))) fc None mc (seg_rom psegs)).
  Proof.
    intros until y31. intros PREc EPG EPL V PB MI ST FR DC MU WM. unfold P_stageW, STAGE_DEPTHP in *.
    pose proof PREc as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
    pose proof (wf_rng vc WF) as Rr. unfold zu64 in Rr.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB. pose proof (rw_cells_bound _ _ _ _ DC) as DB. cbn [cells_size csize Nat.add] in DB.
    rewrite <- EPG in PB.
    (* a0 = V ; jal dsl_u16 *)
    zstep. zstep.
    call (P_dsl_u16_spec vA vc payload); [exact V| exact PB| exact MI| exact (opnd_of_u8_pre' _ _ _ PREc)|].
    try clear V. rename MI0 into MI. rename PC into V. try clear PB. rename POST into PB.
    change (snd (u16_fun (mv_frame_end vc) payload (mv_pc vc))) with (u16_pc vc payload) in V.
    change (fst (u16_fun (mv_frame_end vc) payload (mv_pc vc))) with (u16_val vc payload).
    pose proof (u16_bounds (mv_frame_end vc) payload (mv_pc vc) PCFE) as [U16R PC1R].
    change (fst (u16_fun (mv_frame_end vc) payload (mv_pc vc))) with (u16_val vc payload) in U16R.
    change (snd (u16_fun (mv_frame_end vc) payload (mv_pc vc))) with (u16_pc vc payload) in PC1R.
    (* s0 = cap + 1 ; slli 48 ; srli 48 ; remu *)
    zstep. zstep. zstep. rewrite (land16_small (u16_val vc payload)) by lia.
    zstep. rewrite remu_lit' by lia.
    pose proof (Z.mod_pos_bound (u16_val vc payload) (cap + 1) ltac:(lia)) as NB.
    remember (u16_val vc payload mod (cap + 1)) as n eqn:En.
    (* beqz n *)
    zstep.
    destruct (Z.eq_dec n 0) as [N0|NP].
    - br_t K0. clear K0.
      assert (FS : fill_src vc payload cap = ([], set_pc vc (u16_pc vc payload))).
      { unfold fill_src. rewrite <- En, N0. reflexivity. }
      rewrite FS. cbn [fst snd].
      pose proof (rw_cells_split_CB psegs _ D [] (Z.to_nat cap) junkc [] [0%nat; Z.to_nat cap] DC ltac:(cbn [sum_nat]; lia)) as DC2.
      cbn [mk_CB_cells app firstn skipn] in DC2. clear DC.
      replace (Z_to_bv 64 n) with (Z_to_bv 64 (Z.of_nat (@length byte []))) by (rewrite N0; reflexivity).
      rewrite EPG in PB.
      eapply stageP_epilogue; try eassumption. cbn [length]. rewrite Nat.sub_0_r. exact DC2.
    - br_f K0. clear K0.
      set (vc' := set_pc vc (u16_pc vc payload)) in *.
      set (staged := map (Z_to_bv 8) (fb_list (Z.to_nat n) (mv_rng vc'))).
      assert (LS : length staged = Z.to_nat n) by (subst staged; rewrite length_map, fb_list_length; reflexivity).
      assert (FS : fill_src vc payload cap = (staged, set_rng vc' (fb_last (Z.to_nat n) (mv_rng vc')))).
      { unfold fill_src. fold vc'. rewrite <- En. replace (n =? 0) with false by (symmetry; apply Z.eqb_neq; exact NP). reflexivity. }
      rewrite FS. cbn [fst snd].
      pose proof (rw_cells_split_CB psegs _ D [] (Z.to_nat cap) junkc [] [Z.to_nat n; (Z.to_nat cap - Z.to_nat n)%nat] DC ltac:(cbn [sum_nat]; lia)) as DC2.
      cbn [mk_CB_cells app] in DC2. clear DC.
      pose proof (proj1 (rw_cells_app psegs _ _ [_] _) DC2) as [DClo DChi]. cbn [cells_size csize Nat.add] in DChi. clear DC2.
      replace (D + Z.of_nat (Z.to_nat n + 0)) with (D + n) in DChi by lia.
      pose proof DClo as [[DW _] _]. cbn in DW. destruct DW as [DL _].
      pose proof (rw_cells_of_u8arr _ _ _ _ (u8arr_of_rw_cells _ _ _ _ _ DClo)) as BS. clear DClo.
      set (bs := firstn (Z.to_nat n) junkc) in *.
      assert (LB : Z.of_nat (length bs) = n) by lia.
      (* a0 = dst + n ; a1 = lo32(rand_mult) *)
      zstep. zstep. zstep.
      assert (WFc : vmc_wf vc') by (subst vc'; apply u16_wf; assumption).
      replace (Z_to_bv 64 D) with (Z_to_bv 64 (D + 0)) by (f_equal; lia).
      eapply (tr_sfill_loop (Z.to_nat n) _ vA D 0 n bs vc'); try first [exact WFc| exact MI| exact BS| exact V| unfold VSIZE; lia| lia].
      intros m' y12' y13'.
      rewrite (fillw_fb (Z.to_nat n) 0 (mv_rng vc') bs ltac:(lia) ltac:(lia)). cbn [Z.to_nat firstn app].
      intros V' BS' MU' WM' MI'.
      rewrite skipn_all2 in BS' by lia.
      rewrite app_nil_r in BS'. fold staged in BS'.
      (* j epilogue *)
      zstep.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
        assert (DCf : rw_cells psegs mx D [CB (length staged) staged; CB (Z.to_nat cap - length staged) (firstn (Z.to_nat cap - Z.to_nat n) (skipn (Z.to_nat n) junkc))]) end.
      { apply (proj2 (rw_cells_app psegs _ _ [_] _)). split; [rewrite LS; replace (length bs) with (Z.to_nat n) in BS' by lia; exact BS'|].
        cbn [cells_size csize Nat.add]. rewrite LS. replace (D + Z.of_nat (Z.to_nat n + 0)) with (D + n) by lia.
        eapply rw_cells_transport; [exact DChi| exact MU'| exact WM'| cbn; lia]. }
      replace (Z_to_bv 64 n) with (Z_to_bv 64 (Z.of_nat (length staged))) by (rewrite LS; f_equal; lia).
      eapply stageP_epilogue.
      + exact V'.
      + unfold u8ro in *. rewrite <- EPG. eapply bytes_at_transport; [exact PB| exact MU'| cbn; lia].
      + exact MI'.
      + eapply stk_transport_disjoint; [exact ST| exact MU'| exact WM'| cbn; lia].
      + eapply rw_cells_transport; [exact FR| exact MU'| exact WM'| cbn; lia].
      + exact DCf.
      + unfold P_stageW. eapply munch_trans; [exact MU|]. eapply munch_weaken; [| exact MU']. unfold sub_fp; cbn [outside]; intros; lia.
      + eapply wmono_trans; [exact WM| exact WM'].
  Qed.

  Lemma take_ptrP_pos : forall vc, 0 < take_w vc payload cap -> take_ptrP vc payload = mv_prog vc + u16_pc vc payload.
  Proof.
    intros vc H. unfold take_w, take_ptrP in *. cbv zeta in *. destruct (u16_pc vc payload <? mv_frame_end vc); [reflexivity| lia].
  Qed.

  (** the frame's junk word and the out slot, merged back into one 16-byte band *)
  Lemma frame_merge16 : forall (mx : word -> option byte) (a : list byte) (w0 : word),
    rw_cells psegs mx (sp + -48) [CB 8 a] -> rw_cells psegs mx (sp + -40) [C8 w0] ->
    rw_cells psegs mx (sp + -32) [C8 x18; C8 x9; C8 x8; C8 x1] ->
    rw_cells psegs mx (sp + -48) [CB 16 (a ++ le8 w0); C8 x18; C8 x9; C8 x8; C8 x1].
  Proof.
    intros mx a w0 A B C.
    pose proof (rw_cells_merge psegs mx (sp + -48) [] [CB 8 a; C8 w0] [C8 x18; C8 x9; C8 x8; C8 x1]) as M.
    cbn [cells_size csize cells_bytes cbytes Nat.add app] in M. rewrite app_nil_r in M. apply M.
    apply (proj2 (rw_cells_app psegs _ _ [_] _)). split; [exact A|]. cbn [cells_size csize Nat.add]. replace (sp + -48 + Z.of_nat 8) with (sp + -40) by lia.
    apply (proj2 (rw_cells_app psegs _ _ [_] _)). split; [exact B|]. cbn [cells_size csize Nat.add]. replace (sp + -40 + Z.of_nat 8) with (sp + -32) by lia.
    exact C.
  Qed.

  (** *** the literal path +0xfc from any record [vc] over the same program: dsl_take(V, cap, &n) ; memcpy if n *)
  Lemma stageP_take_path : forall (vc : vmc) (mc : word -> option byte) (junkc c0 : list byte)
      (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    u8_pre vA vc payload -> mv_prog vc = mv_prog v -> mv_prog_len vc = mv_prog_len v ->
    VAT psegs mc vA vc -> u8ro psegs mc (mv_prog v) payload -> mem_inv psegs mc -> stk psegs mc lo (sp + -48) ->
    rw_cells psegs mc (sp + -48) [CB 16 c0; C8 x18; C8 x9; C8 x8; C8 x1] ->
    rw_cells psegs mc D [CB (Z.to_nat cap) junkc] ->
    munch P_stageW m mc -> wmono psegs m mc ->
    evt psegs (P_stage_post (fst (take_src vc payload cap)) (snd (take_src vc payload cap)))
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) x3 x4 y5 y6 y7 (Z_to_bv 64 cap) (Z_to_bv 64 D) y10 y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 vA) x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (Z_to_bv 64 (addr! (AddrP.f_stage_bytes + 0xfc))) fc None mc (seg_rom psegs)).
  Proof.
    intros until y31. intros PREc EPG EPL V PB MI ST FR DC MU WM. unfold P_stageW, STAGE_DEPTHP in *.
    pose proof PREc as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
    pose proof (wf_pc vc WF) as Rpc. pose proof (wf_frame_end vc WF) as Rfe. unfold zu64 in Rpc, Rfe.
    rewrite EPG, EPL in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB. pose proof (rw_cells_bound _ _ _ _ DC) as DB. cbn [cells_size csize Nat.add] in DB.
    pose proof (take_w_range vc payload cap ltac:(lia) PCFE) as WR.
    pose proof (u16_bounds (mv_frame_end vc) payload (mv_pc vc) PCFE) as [_ U16R]. fold (u16_pc vc payload) in U16R.
    (* the out slot at sp-40 as one word cell *)
    pose proof (rw_cells_split_CB psegs mc (sp + -48) [] 16 c0 [C8 x18; C8 x9; C8 x8; C8 x1] [8%nat; 8%nat] FR eq_refl) as FR2.
    cbn [mk_CB_cells app] in FR2. clear FR.
    change [CB 8 (firstn 8 c0); CB 8 (firstn 8 (skipn 8 c0)); C8 x18; C8 x9; C8 x8; C8 x1]
      with ([CB 8 (firstn 8 c0)] ++ [CB 8 (firstn 8 (skipn 8 c0))] ++ [C8 x18; C8 x9; C8 x8; C8 x1]) in FR2.
    apply (proj1 (rw_cells_app _ _ _ _ _)) in FR2. destruct FR2 as [FA FR2].
    apply (proj1 (rw_cells_app _ _ _ _ _)) in FR2. destruct FR2 as [FO FS]. cbn [cells_size csize Nat.add] in FO, FS.
    replace (sp + -48 + Z.of_nat 8) with (sp + -40) in FO, FS by lia.
    replace (sp + -40 + Z.of_nat 8) with (sp + -32) in FS by lia.
    pose proof (rw_cells_CB8_C8 _ _ _ FO) as OC. clear FO.
    assert (SP8' : (sp + -48) mod 8 = 0) by (replace (sp + -48) with (sp - 48) by lia; rewrite Zminus_mod, SP8; reflexivity).
    assert (OA8 : (sp + -40) mod 8 = 0) by (replace (sp + -40) with (sp - 40) by lia; rewrite Zminus_mod, SP8; reflexivity).
    (* a2 = &n ; a0 = V ; a1 = cap ; jal dsl_take *)
    zstep. zstep. zstep. zstep.
    try replace (sp + -48 + 8) with (sp + -40) by lia.
    call (P_dsl_take_spec (sp + -48) vA (sp + -40) vc payload cap lo);
      [exact V | rewrite EPG; exact PB | exact MI | exact PREc | lia | exact OC | exact OA8 | unfold VSIZE; lia | lia
      | rewrite EPG, EPL; lia | exact ST | lia | exact SP8' | lia | rewrite EPG, EPL; lia |].
    try clear V. rename MI0 into MI. rename PC into V. try clear PB. rename PC0 into PB. try clear ST. rename PC1 into ST. rename POST into OC'.
    rewrite EPG in PB.
    pose proof WR as (W0 & W1 & W2). set (w := take_w vc payload cap) in *.
    (* ld n ; beqz n *)
    zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
      assert (FR' : rw_cells psegs mx (sp + -48) [CB 16 (firstn 8 c0 ++ le8 (Z_to_bv 64 w)); C8 x18; C8 x9; C8 x8; C8 x1])
        by (apply frame_merge16; assumption) end.
    destruct (Z.eq_dec w 0) as [W00|WP].
    - br_t K0. clear K0.
      assert (TS : take_src vc payload cap = ([], take_vmc vc payload cap)).
      { unfold take_src. fold w. rewrite W00. reflexivity. }
      rewrite TS. cbn [fst snd].
      pose proof (rw_cells_split_CB psegs _ D [] (Z.to_nat cap) junkc [] [0%nat; Z.to_nat cap] DC ltac:(cbn [sum_nat]; lia)) as DC2.
      cbn [mk_CB_cells app firstn skipn] in DC2. clear DC.
      replace (Z_to_bv 64 w) with (Z_to_bv 64 (Z.of_nat (@length byte []))) by (rewrite W00; reflexivity).
      eapply stageP_epilogue; try eassumption. cbn [length]. rewrite Nat.sub_0_r. exact DC2.
    - br_f K0. clear K0. zstep.
      rewrite (take_ptrP_pos vc) by lia. rewrite EPG.
      set (src := firstn (Z.to_nat w) (skipn (Z.to_nat (u16_pc vc payload)) payload)).
      assert (TS : take_src vc payload cap = (src, take_vmc vc payload cap)) by reflexivity.
      rewrite TS. cbn [fst snd].
      pose proof (bytes_at_skipnP _ _ _ (Z.to_nat (u16_pc vc payload)) PB) as S1.
      replace (Z.of_nat (Nat.min (Z.to_nat (u16_pc vc payload)) (length payload))) with (u16_pc vc payload) in S1
        by (clear - Rpc U16R FEPL PL; lia).   (*                  lia over the four facts it needs *)
      pose proof (bytes_at_firstnP _ _ _ (Z.to_nat w) S1) as SRC. fold src in SRC.
      assert (LEN : Z.of_nat (length src) = w)
        by (subst src; rewrite length_firstn, length_skipn; clear - W0 W1 Rpc U16R FEPL PL; lia).                        
      eapply (stageP_copy src junkc w (mv_prog v + u16_pc vc payload) (take_vmc vc payload cap)); try eassumption; try lia.
  Qed.

  (** *** the handle path +0x68 from record [vc]: hn = 0 ; p = dsl_hget(V, kind, &hn) ; null -> the filler path ;
      hn = min hn cap ; memcpy if hn *)
  Lemma stageP_hget_path : forall (vc : vmc) (mc : word -> option byte) (junkc c0 : list byte)
      (y1 y5 y6 y7 y10 y11 y12 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    u8_pre vA vc payload -> mv_prog vc = mv_prog v -> mv_prog_len vc = mv_prog_len v ->
    (forall k p n, hget_res vc payload kind = Some (k, p, n) -> p <> 0 ->
       bytes_at psegs m p hsrc /\ Z.of_nat (length hsrc) = n
       /\ (p + n <= D \/ D + cap <= p) /\ (p + n <= vA \/ vA + VSIZE <= p) /\ (p + n <= lo \/ sp <= p)) ->
    VAT psegs mc vA vc -> u8ro psegs mc (mv_prog v) payload -> mem_inv psegs mc -> stk psegs mc lo (sp + -48) ->
    rw_cells psegs mc (sp + -48) [CB 16 c0; C8 x18; C8 x9; C8 x8; C8 x1] ->
    rw_cells psegs mc D [CB (Z.to_nat cap) junkc] ->
    munch P_stageW m mc -> wmono psegs m mc ->
    let v2 := set_pc vc (u8_pc vc) in
    let res := match hget_res vc payload kind with
               | Some (_, p, n) => if p =? 0 then fill_src v2 payload cap else (firstn (Z.to_nat (Z.min n cap)) hsrc, v2)
               | None => fill_src v2 payload cap
               end in
    evt psegs (P_stage_post (fst res) (snd res))
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) x3 x4 y5 y6 y7 (Z_to_bv 64 cap) (Z_to_bv 64 D) y10 y11 y12 (Z_to_bv 64 kind) y14 y15 y16 y17
               (Z_to_bv 64 vA) x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (Z_to_bv 64 (addr! (AddrP.f_stage_bytes + 0x68))) fc None mc (seg_rom psegs)).
  Proof.
    intros until y31. intros PREc EPG EPL HSc V PB MI ST FR DC MU WM. cbv zeta. unfold P_stageW, STAGE_DEPTHP in *.
    pose proof PREc as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
    pose proof (wf_h_len vc WF) as HL. unfold NHANDLES in HL.
    rewrite EPG, EPL in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB. pose proof (rw_cells_bound _ _ _ _ DC) as DB. cbn [cells_size csize Nat.add] in DB.
    pose proof (u8_pre_next _ _ _ PREc) as PRE2.
    (* sd zero, 8(sp) ; addi a2 ; mv a0 ; mv a1 ; jal dsl_hget *)
    vat_open V. zstep. zstep. zstep. zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => set (m3 := mx) in * end.
    assert (V3 : VAT psegs m3 vA vc) by (vat_close; exact V). clear V.
    lazymatch goal with H : rw_cells psegs m3 (sp + -48) [?a; ?b; ?c; ?d; ?e; ?f] |- _ =>
      change [a; b; c; d; e; f] with ([a] ++ [b] ++ [c; d; e; f]) in H; apply (proj1 (rw_cells_app _ _ _ _ _)) in H; destruct H as [FA H'];
      apply (proj1 (rw_cells_app _ _ _ _ _)) in H'; destruct H' as [SN FS]; cbn [cells_size csize Nat.add app] in SN, FS end.
    replace (sp + -48 + Z.of_nat 8) with (sp + -40) in SN, FS by lia. replace (sp + -40 + Z.of_nat 8) with (sp + -32) in FS by lia.
    (* the transports every continuation needs *)
    assert (TR : forall (m4 : word -> option byte),
              munch [(vA + 16, vA + 24); (sp + -40, sp + -40 + 8)] m3 m4 -> wmono psegs m3 m4 ->
              rw_cells psegs m4 (sp + -48) [CB 8 (firstn 8 c0)] /\ rw_cells psegs m4 (sp + -32) [C8 x18; C8 x9; C8 x8; C8 x1]
              /\ stk psegs m4 lo (sp + -48) /\ u8ro psegs m4 (mv_prog v) payload /\ rw_cells psegs m4 D [CB (Z.to_nat cap) junkc]
              /\ munch [(vA + 16, vA + 24); (vA + 168, vA + 176); (D, D + cap); (sp - 80, sp)] m m4 /\ wmono psegs m m4).
    { intros m4 MU4 WM4. split; [eapply rw_cells_transport; [exact FA| exact MU4| exact WM4| cbn; lia]|].
      split; [eapply rw_cells_transport; [exact FS| exact MU4| exact WM4| cbn; lia]|].
      split; [eapply stk_transport_disjoint; [exact ST| exact MU4| exact WM4| cbn; lia]|].
      split; [unfold u8ro in *; eapply bytes_at_transport; [exact PB| exact MU4| cbn; lia]|].
      split; [eapply rw_cells_transport; [exact DC| exact MU4| exact WM4| cbn; lia]|].
      split; [eapply munch_trans; [exact MU|]; eapply munch_weaken; [| exact MU4]; unfold sub_fp; cbn [outside]; intros; lia|].
      eapply wmono_trans; [exact WM| exact WM4]. }
    eapply (tr_hget _ vA (sp + -40) kind vc payload _ m3 F fc);
      [exact V3| exact WF| exact MI| lia| lia| rewrite EPG; exact PB| rewrite EPL; exact PL| rewrite EPG, EPL; lia| exact PCFE| rewrite EPL; exact FEPL
      | exact SN| lia| lia| exact HK| |].
    - (* not found: the filler path *)
      intros m4 y13' y14' y15' y16' NF V4 SN4 MU4 WM4 MI4.
      pose proof (mscan_hget_scan 16 0 (chb vc payload) kind (mv_h vc) HL) as BS. rewrite NF, Z.add_0_r, chb_u8 in BS.
      assert (HR : hget_res vc payload kind = None) by (unfold hget_res; exact BS).
      rewrite HR. rewrite chpc_u8 in V4.
      destruct (TR m4 MU4 WM4) as (FA4 & FS4 & ST4 & PB4 & DC4 & MU' & WM').
      pose proof (frame_merge16 m4 _ _ FA4 SN4 FS4) as FR4.
      rewrite (ret_pc_even (addr! (AddrP.f_stage_bytes + 0x7c))) by (cbn; lia).
      zstep. br_t K0. clear K0.
      eapply (stageP_fill_path (set_pc vc (u8_pc vc))); try eassumption; cbn; assumption.
    - (* found *)
      intros slot m4 y13' y14' y15' y16' FD. cbv zeta. intros V4 SN4 MU4 WM4 MI4.
      set (e := nth (Z.to_nat slot) (mv_h vc) hzero) in *.
      pose proof (mscan_hget_scan 16 0 (chb vc payload) kind (mv_h vc) HL) as BS. rewrite FD, Z.add_0_r, chb_u8 in BS.
      destruct BS as (BS & SLR & HKe). fold e in BS, HKe.
      pose proof (hget_scan_wf _ _ _ _ _ (wf_h _ WF) BS) as EWF.
      assert (ER : hget_res vc payload kind = Some (hkd e, hpp e, hnn e)) by (unfold hget_res; rewrite BS; destruct e as [[k p] n]; reflexivity).
      destruct e as [[ek ep] en] eqn:EE. unfold hkd, hpp, hnn in *. cbn [fst snd] in *. cbn in EWF. unfold zi31, zu64 in EWF.
      rewrite ER. rewrite chpc_u8 in V4.
      destruct (TR m4 MU4 WM4) as (FA4 & FS4 & ST4 & PB4 & DC4 & MU' & WM').
      rewrite (ret_pc_even (addr! (AddrP.f_stage_bytes + 0x7c))) by (cbn; lia).
      (* beqz p *)
      zstep.
      destruct (Z.eq_dec ep 0) as [P0|PNZ].
      + subst ep. br_t K0. clear K0. rewrite Z.eqb_refl.
        pose proof (frame_merge16 m4 _ _ FA4 SN4 FS4) as FR4.
        eapply (stageP_fill_path (set_pc vc (u8_pc vc))); try eassumption; cbn; assumption.
      + br_f K0. clear K0. replace (ep =? 0) with false by (symmetry; apply Z.eqb_neq; exact PNZ).
        destruct (HSc ek ep en ER PNZ) as (HB & HLn & HD1 & HV1 & HS1).
        assert (HB4 : bytes_at psegs m4 ep hsrc) by (eapply bytes_at_transport; [exact HB | exact MU' | cbn [disjoint_from]; lia]).
        clear HB.
        (* mv a1, a0 ; ld a0, 8(sp) ; bltu cap, hn *)
        zstep. zstep. zstep.
        pose proof (frame_merge16 m4 _ _ FA4 SN4 FS4) as FR4.
        destruct (Z.ltb_spec cap en) as [GT|LE].
        * br_t K1. clear K1. rewrite Z.min_r by lia.
          (*                  the arithmetic side goals first, each by lia over the facts it needs *)
          assert (Q1 : Z.of_nat (length (firstn (Z.to_nat cap) hsrc)) = cap) by (rewrite length_firstn; clear - HLn GT HC; lia).
          assert (Q2 : 0 <= cap <= cap) by (clear - HC; lia).
          assert (Q3 : ep + cap <= D \/ D + cap <= ep) by (clear - HD1 GT HC EWF; lia).
          assert (Q4 : ep < 2^64) by (clear - EWF; lia).
          eapply (stageP_copy (firstn (Z.to_nat cap) hsrc) junkc cap ep); try eassumption.
          apply bytes_at_firstnP; exact HB4.
        * br_f K1. clear K1. rewrite Z.min_l by lia.
          (* mv s0, a0 ; bnez a0 *)
          zstep. zstep.
          destruct (Z.eq_dec en 0) as [N0|NNZ].
          -- br_f K2. clear K2. rewrite N0. cbn [Z.to_nat firstn fst snd].
             (* li s0, 0 ; j epilogue *)
             zstep. zstep.
             pose proof (rw_cells_split_CB psegs _ D [] (Z.to_nat cap) junkc [] [0%nat; Z.to_nat cap] DC4 ltac:(cbn [sum_nat]; lia)) as DC2.
             cbn [mk_CB_cells app firstn skipn] in DC2.
             change (Z_to_bv 64 0) with (Z_to_bv 64 (Z.of_nat (@length byte []))).
             eapply stageP_epilogue; try eassumption. cbn [length]. rewrite Nat.sub_0_r. exact DC2.
          -- br_t K2. clear K2.
             (*                  the arithmetic side goals first *)
             assert (Q1 : Z.of_nat (length (firstn (Z.to_nat en) hsrc)) = en) by (rewrite length_firstn; clear - HLn EWF; lia).
             assert (Q2 : 0 <= en <= cap) by (clear - LE EWF; lia).
             assert (Q4 : ep < 2^64) by (clear - EWF; lia).
             eapply (stageP_copy (firstn (Z.to_nat en) hsrc) junkc en ep); try eassumption.
             apply bytes_at_firstnP; exact HB4.
  Qed.

  (** *** stage_bytes(V, dst, cap, kind) at P_STAGE_BYTES: a0 = vA, a1 = dst, a2 = cap, a3 = kind *)
  Lemma P_dsl_stage_spec_ : forall (x5 x6 x7 x14 x15 x16 x17 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) payload -> mem_inv psegs m -> stk psegs m lo sp ->
    rw_cells psegs m D [CB (Z.to_nat cap) junk] ->
    (forall k p n, hget_res (set_pc v (u8_pc v)) payload kind = Some (k, p, n) -> p <> 0 ->
       bytes_at psegs m p hsrc /\ Z.of_nat (length hsrc) = n
       /\ (p + n <= D \/ D + cap <= p) /\ (p + n <= vA \/ vA + VSIZE <= p) /\ (p + n <= lo \/ sp <= p)) ->
    evt psegs (P_stage_post (fst (stage_res v payload cap kind hsrc)) (snd (stage_res v payload cap kind hsrc)))
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 D) (Z_to_bv 64 cap) (Z_to_bv 64 kind) x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_STAGE_BYTES) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI ST DC HS. unfold P_stageW, STAGE_DEPTHP, P_STAGE_BYTES in *.
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_pc v WF) as Rpc. pose proof (wf_frame_end v WF) as Rfe. pose proof (wf_prog v WF) as Rpg.
    unfold zu64 in Rpc, Rfe, Rpg.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB. pose proof (rw_cells_bound _ _ _ _ DC) as DB. cbn [cells_size csize Nat.add] in DB.
    pose proof (munch_refl [(vA + 16, vA + 24); (vA + 168, vA + 176); (D, D + cap); (sp - 80, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* addi sp ; sd ra ; sd s0 ; sd s1 ; sd s2 ; mv s0 ; mv s2 ; ld pc ; ld fe ; mv s1 ; bgeu pc, fe *)
    zstep. carve_frame 48%nat ST. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. zstep.
    zstep.
    unfold stage_res.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - (* the choice byte *)
      br_f B. clear B.
      destruct (nth_error_in payload (mv_pc v) ltac:(lia) ltac:(lia)) as (b & NB & ZB).
      pose proof (zbyte_at_range payload (mv_pc v)) as BR.
      (* ld prog ; addi ; sd pc *)
      zstep. zstep. zstep.
      pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v) b (wa (mv_prog v + mv_pc v)) PB NB ltac:(lia) eq_refl) as RD.
      (* add ; lbu ; li 171 ; mul ; srli ; slli ; subw ; subw ; andi *)
      zstep. zstep. do 7 zstep.
      lazymatch goal with |- evt _ _ (MS ?r _ _ _ _ _ _) =>
        lazymatch r with context [Z_to_bv 64 (Z.land ?ee 255)] =>
          lazymatch ee with context [?bt * 171] => change (Z.land ee 255) with (mod3_exprP bt) end end end.
      rewrite <- ?ZB.
      set (bb := zbyte_at payload (mv_pc v)) in *.
      rewrite (mod3_exprP_eq bb) by lia.
      assert (UV : u8_val v payload = bb) by (unfold u8_val; rewrite (proj2 (Z.ltb_lt _ _) LT); reflexivity).
      assert (UP : u8_pc v = mv_pc v + 1) by (unfold u8_pc; rewrite (proj2 (Z.ltb_lt _ _) LT); reflexivity).
      rewrite UV, UP. rewrite UP in HS.
      pose proof (u8_pre_next vA v payload PRE) as PRE1. rewrite UP in PRE1.
      pose proof (Z.mod_pos_bound bb 3 ltac:(lia)) as M3.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => assert (V1 : VAT psegs mx vA (set_pc v (mv_pc v + 1))) by (vat_close; assumption) end.
      clear V.
      (* li a1, 1 ; beq pick, 1 *)
      zstep. zstep.
      destruct (Z.eq_dec (bb mod 3) 1) as [PK1|NK1].
      + br_t K0. clear K0. rewrite PK1. cbn [Z.eqb Pos.eqb].
        eapply (stageP_take_path (set_pc v (mv_pc v + 1))); try eassumption; reflexivity.
      + br_f K0. clear K0. zstep.
        destruct (Z.eq_dec (bb mod 3) 0) as [PK0|NK0].
        * br_f K1. clear K1. rewrite PK0. cbn [Z.eqb Pos.eqb].
          eapply (stageP_hget_path (set_pc v (mv_pc v + 1))); try eassumption; reflexivity.
        * br_t K1. clear K1. replace (bb mod 3) with 2 by lia. cbn [Z.eqb Pos.eqb].
          eapply (stageP_fill_path (set_pc v (mv_pc v + 1))); try eassumption; reflexivity.
    - (* no byte left: pick = 0, the handle path with V unchanged *)
      br_t B. clear B.
      assert (UV : u8_val v payload = 0) by (unfold u8_val; rewrite (proj2 (Z.ltb_ge _ _) GE); reflexivity).
      assert (UP : u8_pc v = mv_pc v) by (unfold u8_pc; rewrite (proj2 (Z.ltb_ge _ _) GE); reflexivity).
      rewrite UV, Zmod_0_l. cbn [Z.eqb Pos.eqb].
      rewrite UP, set_pc_same. rewrite UP, set_pc_same in HS.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => assert (V1 : VAT psegs mx vA v) by (vat_close; assumption) end.
      clear V.
      eapply (stageP_hget_path v); try eassumption; reflexivity.
  Qed.
End Proof.

(** ** the closed contract *)
Lemma P_dsl_stage_spec : forall (sp vA D : Z) (v : vmc) (payload : list byte) (cap kind lo : Z) (junk hsrc : list byte)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegs m vA v -> u8ro psegs m (mv_prog v) payload -> mem_inv psegs m -> u8_pre vA v payload ->
  0 <= kind < 2^31 -> 1 <= cap <= 65535 ->
  rw_cells psegs m D [CB (Z.to_nat cap) junk] -> 0 < D -> D + cap < 2^64 ->
  (D + cap <= vA \/ vA + VSIZE <= D) -> (D + cap <= lo \/ sp <= D) -> (D + cap <= mv_prog v \/ mv_prog v + mv_prog_len v <= D) ->
  (forall k p n, hget_res (set_pc v (u8_pc v)) payload kind = Some (k, p, n) -> p <> 0 ->
     bytes_at psegs m p hsrc /\ Z.of_nat (length hsrc) = n
     /\ (p + n <= D \/ D + cap <= p) /\ (p + n <= vA \/ vA + VSIZE <= p) /\ (p + n <= lo \/ sp <= p)) ->
  stk psegs m lo sp -> lo + STAGE_DEPTHP <= sp -> AddrP.img_hi <= lo -> sp mod 8 = 0 ->
  sp <= vA -> mv_prog v + mv_prog_len v <= lo ->
  evt psegs (P_stage_post x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 F fc sp vA D v payload cap lo m
               (fst (stage_res v payload cap kind hsrc)) (snd (stage_res v payload cap kind hsrc)))
    (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 D) (Z_to_bv 64 cap) (Z_to_bv 64 kind) x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_STAGE_BYTES) fc None m (seg_rom psegs)).
Proof. intros. eapply P_dsl_stage_spec_; eassumption. Qed.

(** the record stays a [u8_pre] record over the same program (well formed, cursor inside the frame), and the count is at most cap *)
Lemma fill_src_pre_next : forall vA vc payload cap, u8_pre vA vc payload -> u8_pre vA (snd (fill_src vc payload cap)) payload.
Proof.
  intros vA vc payload cap PRE. unfold fill_src.
  destruct (u16_val vc payload mod (cap + 1) =? 0); cbn [fst snd]; [apply u16_pre_next; exact PRE|].
  pose proof (u16_pre_next vA vc payload PRE) as (WF & AL & VP & VB & PL & LE & FE & PP & SEP).
  split; [apply set_rng_wfP; [exact WF| apply fb_last_range; exact (wf_rng _ WF)]|]. vmcbn. vmcbn_in PL. vmcbn_in LE. vmcbn_in FE. vmcbn_in PP. vmcbn_in SEP.
  repeat split; assumption.
Qed.

Lemma stage_pre_next : forall vA v payload cap kind hsrc, u8_pre vA v payload -> 0 <= cap ->
  u8_pre vA (snd (stage_res v payload cap kind hsrc)) payload.
Proof.
  intros vA v payload cap kind hsrc PRE Hc. pose proof (u8_pre_next vA v payload PRE) as PRE1. unfold stage_res.
  destruct (u8_val v payload mod 3 =? 1); [cbn [take_src fst snd]; apply take_pre_next; [exact Hc| exact PRE1]|].
  destruct (u8_val v payload mod 3 =? 2); [apply fill_src_pre_next; exact PRE1|].
  pose proof (u8_pre_next vA _ payload PRE1) as PRE2.
  destruct (hget_res (set_pc v (u8_pc v)) payload kind) as [[[k p] n]|]; [| apply fill_src_pre_next; exact PRE2].
  destruct (p =? 0); [apply fill_src_pre_next; exact PRE2| cbn [fst snd]; exact PRE2].
Qed.

Lemma stage_same_prog : forall v payload cap kind hsrc,
  mv_prog (snd (stage_res v payload cap kind hsrc)) = mv_prog v /\ mv_prog_len (snd (stage_res v payload cap kind hsrc)) = mv_prog_len v
  /\ mv_frame_end (snd (stage_res v payload cap kind hsrc)) = mv_frame_end v /\ mv_h (snd (stage_res v payload cap kind hsrc)) = mv_h v.
Proof.
  intros v payload cap kind hsrc. unfold stage_res, take_src, fill_src, take_vmc.
  destruct (u8_val v payload mod 3 =? 1); [cbn; repeat split; reflexivity|].
  destruct (u8_val v payload mod 3 =? 2). { destruct (_ =? 0); cbn; repeat split; reflexivity. }
  destruct (hget_res (set_pc v (u8_pc v)) payload kind) as [[[k p] n]|].
  - destruct (p =? 0); [destruct (_ =? 0); cbn; repeat split; reflexivity| cbn; repeat split; reflexivity].
  - destruct (_ =? 0); cbn; repeat split; reflexivity.
Qed.

Lemma stage_len : forall v payload cap kind hsrc, 0 <= cap -> mv_pc v <= mv_frame_end v ->
  Z.of_nat (length (fst (stage_res v payload cap kind hsrc))) <= cap.
Proof.
  intros v payload cap kind hsrc Hc LE. unfold stage_res, take_src, fill_src.
  assert (FL : forall vc, Z.of_nat (length (fst (let n := u16_val vc payload mod (cap + 1) in let vc' := set_pc vc (u16_pc vc payload) in
            if n =? 0 then ([], vc') else (map (Z_to_bv 8) (fb_list (Z.to_nat n) (mv_rng vc')), set_rng vc' (fb_last (Z.to_nat n) (mv_rng vc')))))) <= cap).
  { intros vc. cbv zeta. pose proof (Z.mod_pos_bound (u16_val vc payload) (cap + 1) ltac:(lia)) as B.
    destruct (u16_val vc payload mod (cap + 1) =? 0); cbn [fst snd length]; [lia|]. rewrite length_map, fb_list_length. lia. }
  destruct (u8_val v payload mod 3 =? 1).
  { cbn [fst snd]. rewrite length_firstn. pose proof (take_w_range (set_pc v (u8_pc v)) payload cap Hc ltac:(cbn; pose proof (u8_pc_mono v LE); lia)) as (A & B & C). lia. }
  destruct (u8_val v payload mod 3 =? 2); [apply FL|].
  destruct (hget_res (set_pc v (u8_pc v)) payload kind) as [[[k p] n]|]; [| apply FL].
  destruct (p =? 0); [apply FL|]. cbn [fst snd]. rewrite length_firstn. lia.
Qed.

(** the CONSUMER form: the post with its footprint and fields spelled out (what Lib/Tac's [call] transports against) *)
Definition P_stage_postW (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (F : bvmap 5 word) (fc : bv 32)
    (sp vA D : Z) (v : vmc) (payload : list byte) (cap lo : Z) (m : word -> option byte)
    (staged : list byte) (vf : vmc) : machine_state -> Prop :=
  fun ms' => exists (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (junk' : list byte) (m' : word -> option byte),
    ms' = MS (mkR x1 (Z_to_bv 64 sp) x3 x4 y5 y6 y7 x8 x9 (Z_to_bv 64 (Z.of_nat (length staged))) y11 y12 y13 y14 y15 y16 y17 x18 x19 x20
                 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
             F (ret_pc x1) fc None m' (seg_rom psegs)
    /\ munch [(vA + 16, vA + 24); (vA + 168, vA + 176); (D, D + cap); (sp - 80, sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ VAT psegs m' vA vf /\ u8ro psegs m' (mv_prog v) payload /\ stk psegs m' lo sp
    /\ rw_cells psegs m' D [CB (length staged) staged; CB (Z.to_nat cap - length staged) junk'].

Lemma P_dsl_stage_specW : forall (sp vA D : Z) (v : vmc) (payload : list byte) (cap kind lo : Z) (junk hsrc : list byte)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegs m vA v -> u8ro psegs m (mv_prog v) payload -> mem_inv psegs m -> u8_pre vA v payload ->
  0 <= kind < 2^31 -> 1 <= cap <= 65535 ->
  rw_cells psegs m D [CB (Z.to_nat cap) junk] -> 0 < D -> D + cap < 2^64 ->
  (D + cap <= vA \/ vA + VSIZE <= D) -> (D + cap <= lo \/ sp <= D) -> (D + cap <= mv_prog v \/ mv_prog v + mv_prog_len v <= D) ->
  (forall k p n, hget_res (set_pc v (u8_pc v)) payload kind = Some (k, p, n) -> p <> 0 ->
     bytes_at psegs m p hsrc /\ Z.of_nat (length hsrc) = n
     /\ (p + n <= D \/ D + cap <= p) /\ (p + n <= vA \/ vA + VSIZE <= p) /\ (p + n <= lo \/ sp <= p)) ->
  stk psegs m lo sp -> lo + STAGE_DEPTHP <= sp -> AddrP.img_hi <= lo -> sp mod 8 = 0 ->
  sp <= vA -> mv_prog v + mv_prog_len v <= lo ->
  evt psegs (P_stage_postW x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 F fc sp vA D v payload cap lo m
               (fst (stage_res v payload cap kind hsrc)) (snd (stage_res v payload cap kind hsrc)))
    (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 D) (Z_to_bv 64 cap) (Z_to_bv 64 kind) x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_STAGE_BYTES) fc None m (seg_rom psegs)).
Proof.
  intros. eapply evt_mono; [eapply P_dsl_stage_spec; eassumption|].
  intros ms' PO. unfold P_stage_post, P_stageW in PO. exact PO.
Qed.
