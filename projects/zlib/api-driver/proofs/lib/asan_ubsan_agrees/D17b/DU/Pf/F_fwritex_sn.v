(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                   + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]





 *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                 , map                *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac ITree Nodes Decode SysStep Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_sn.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import F_syscalls F_memcpy StdioFiles Stdio_kit Stdio_kit2 F_fwritex_gen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_snfile F_sn_write.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Notation mem := (word -> option byte).
Ltac hideH H := lazymatch type of H with ?T => change T with (hide T) in H end.

(** ** (1) no room: the tail call [f->write(f, s, l)] *)
Definition fwxsn_nofit_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (Fp S l lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 (Z_to_bv 64 SN_WRITE) t2 s0 s1 (Z_to_bv 64 Fp) (Z_to_bv 64 S) (Z_to_bv 64 l) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 SN_WRITE) fc None m' (seg_rom psegs)
    /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned sp).

Lemma fwxsn_nofit : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem)
    (Fp : Z) (flags : word) (wend wpos wbase bufp bufsize CK : Z) (mode : word) (S l lo : Z),
  rw_cells psegs m Fp (snfile_cells flags wend wpos wbase bufp bufsize mode CK) ->
  a0 = Z_to_bv 64 S -> a1 = Z_to_bv 64 l -> a2 = Z_to_bv 64 Fp ->
  (0 < wend < 2^64) -> (0 <= wpos <= wend) -> (wend - wpos < l < 2^64) -> (0 <= S < 2^64) ->
  stk psegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 64) -> (0 <= lo) ->
  mem_inv psegs m ->
  (Fp + 232 <= lo \/ bv_unsigned sp <= Fp) ->
  evt psegs (fwxsn_nofit_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc Fp S l lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrU.f___fwritex) fc None m (seg_rom psegs)).
Proof.
  intros until lo. intros FC -> -> -> WEND WPOS L SR ST LO LO0 MI SEPF.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  unfold snfile_cells in FC.
  carve_frame 64%nat ST.
  do 13 step.
  if_cases Hw; zify_cond Hw. 1:{ exfalso. lia. }
  do 3 step.
  if_cases Hr; zify_cond Hr. 1:{ exfalso. rewrite land_W64, Z.mod_small in Hr by lia. lia. }
  do 13 step.
  rewrite (ret_pc_even SN_WRITE) by (first [unfold SN_WRITE; lia | reflexivity]).
  release_frame FR ST (bv_unsigned sp).
  unfold fwxsn_nofit_post. sys_finish.
Qed.


(** ** (2) the common tail at        : [memcpy(f->wpos, s, l); f->wpos += l; return l+i]
    (inside the function: frame at sp-64 holds s5 s4 s3 s2 s1 s0 ra of the CALLER at +8..+56;
    registers s0 = f, s1 = l, s2 = s, s3 = i, a0 = f->wpos). *)
Definition fwxsn_ret_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (Fp : Z) (flags : word) (wend wpos wbase bufp bufsize CK : Z) (mode : word)
    (cap : nat) (junk src : list byte) (S l r lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(lo, bv_unsigned sp); (Fp + 40, Fp + 48); (wpos, wpos + l)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned sp)
    /\ rw_cells psegs m' Fp (snfile_cells flags wend (wpos + l) wbase bufp bufsize mode CK)
    /\ rw_cells psegs m' wpos [CB (length src) src; CB (cap - length src) (skipn (length src) junk)]
    /\ bytes_at psegs m' S src.

Lemma fwxsn_tail : forall (x1 ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (s0v s1v s2v s3v s4v s5v : word) (j8 : list byte)
    (F : bvmap 5 word) (fc : bv 32) (m0 m : mem)
    (Fp : Z) (flags : word) (wend wpos wbase bufp bufsize CK : Z) (mode : word)
    (cap : nat) (junk src : list byte) (S l i lo : Z),
  rw_cells psegs m (bv_unsigned sp + -64) [CB 8 j8; C8 s5v; C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 ra] ->
  rw_cells psegs m Fp (snfile_cells flags wend wpos wbase bufp bufsize mode CK) ->
  rw_cells psegs m wpos [CB cap junk] -> (length src <= cap)%nat ->
  bytes_at psegs m S src -> Z.of_nat (length src) = l ->
  stk psegs m lo (bv_unsigned sp + -64) -> (0 <= lo <= bv_unsigned sp - 64) -> (bv_unsigned sp < 2^63) ->
  munch [(lo, bv_unsigned sp); (Fp + 40, Fp + 48); (wpos, wpos + l)] m0 m -> wmono psegs m0 m -> mem_inv psegs m ->
  (0 <= Fp) -> (Fp + 232 <= lo \/ bv_unsigned sp <= Fp) ->
  (0 <= wpos) -> (wpos + Z.of_nat cap < 2^64) -> (wpos + Z.of_nat cap <= lo \/ bv_unsigned sp <= wpos) ->
  (wpos + Z.of_nat cap <= Fp \/ Fp + 232 <= wpos) ->
  (S + l <= wpos \/ wpos + l <= S) -> (S + l <= lo \/ bv_unsigned sp <= S) -> (S + l <= Fp + 40 \/ Fp + 48 <= S) ->
  (0 <= i) -> (i + l < 2^63) -> (S < 2^64) ->
  evt psegs (fwxsn_ret_post ra sp gp tp s0v s1v s2v s3v s4v s5v s6 s7 s8 s9 s10 s11 F fc
               Fp flags wend wpos wbase bufp bufsize CK mode cap junk src S l (i + l) lo m0)
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 Fp) (Z_to_bv 64 l)
               (Z_to_bv 64 wpos) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 S) (Z_to_bv 64 i) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrU.f___fwritex + 0xf8))) fc None m (seg_rom psegs)).
Proof.
  intros until lo. intros FR FC DST CAP SRC LEN ST LO0 SPHI MU WM MI Fp0 SEPF W0 WHI SEPW1 SEPW2 SEPS1 SEPS2 SEPS3 I0 IL SHI.
  pose proof (rw_cells_bound _ _ _ _ DST) as BD. cbn [cells_size csize Nat.add] in BD. rewrite Nat.add_0_r in BD.
  assert (LJ : length junk = cap) by (destruct DST as [[WF _] _]; cbn in WF; exact (proj1 WF)).
  pose proof (rw_cells_bound _ _ _ _ FC) as BF.
  pose proof (bytes_at_bound _ _ _ _ SRC) as BS.
  unfold snfile_cells in FC.
  (* split the destination: l bytes for memcpy | rest *)
  apply (rw_cells_split_CB psegs _ _ [] cap junk [] [length src; cap - length src]%nat) in DST; [ | cbn; lia ].
  cbn [mk_CB_cells app] in DST.
  apply (proj1 (rw_cells_app psegs _ _ [_] _)) in DST. destruct DST as [DSTa DSTb].
  cbn [cells_size csize Nat.add] in DSTb. rewrite Nat.add_0_r in DSTb.
  step. step. step.
  replace (Z_to_bv 64 l : word) with (Z_to_bv 64 (Z.of_nat (length src)) : word) by (rewrite LEN; reflexivity).
  assert (SEPfr : bv_unsigned sp + -64 + 64 <= wpos \/ wpos + Z.of_nat (length src) <= bv_unsigned sp + -64) by lia.
  call OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.F_fwritex_gen.memcpy_callw.
  1:{ exact SRC. }
  1:{ rewrite Nat2Z.id. reflexivity. }
  1:{ rewrite Nat2Z.id. exact DSTa. }
  1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ exact MI. }
  rewrite !Nat2Z.id in *.
  change psegs with psegs in *.
  do 4 step.
  do 9 step.
  release_frame FR ST (bv_unsigned sp).
  rewrite firstn_all2 in DSTb by (rewrite length_skipn; lia).
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (DST' : rw_cells psegs mm wpos ([CB (length src) src] ++ [CB (cap - length src)%nat (skipn (length src) junk)]))
      by (apply (proj2 (rw_cells_app psegs _ _ [_] _)); split; [exact PC|]; cbn [cells_size csize]; rewrite Nat.add_0_r; exact DSTb)
  end.
  cbn [app] in DST'. rewrite !LEN in *.
  unfold fwxsn_ret_post, snfile_cells. sys_finish.
Qed.


(** ** (3) room and no line buffering ([lbf < 0]): append into the buffer.
    [cap] = wend - wpos bytes of buffer space at [wpos]. *)
Lemma fwxsn_fit : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem)
    (Fp : Z) (flags : word) (wend wpos wbase bufp bufsize CK : Z) (mode : word)
    (cap : nat) (junk src : list byte) (S l lo : Z),
  rw_cells psegs m Fp (snfile_cells flags wend wpos wbase bufp bufsize mode CK) ->
  rw_cells psegs m wpos [CB cap junk] -> Z.of_nat cap = wend - wpos ->
  bytes_at psegs m S src -> Z.of_nat (length src) = l ->
  a0 = Z_to_bv 64 S -> a1 = Z_to_bv 64 l -> a2 = Z_to_bv 64 Fp ->
  (0 < wend < 2^64) -> (0 <= wpos) -> (l <= wend - wpos) -> (S < 2^64) ->
  stk psegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 64) -> (0 <= lo) -> (bv_unsigned sp < 2^63) ->
  mem_inv psegs m ->
  (0 <= Fp) -> (Fp + 232 <= lo \/ bv_unsigned sp <= Fp) ->
  (wend <= lo \/ bv_unsigned sp <= wpos) -> (wend <= Fp \/ Fp + 232 <= wpos) ->
  (S + l <= wpos \/ wend <= S) -> (S + l <= lo \/ bv_unsigned sp <= S) -> (S + l <= Fp \/ Fp + 232 <= S) ->
  evt psegs (fwxsn_ret_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
               Fp flags wend wpos wbase bufp bufsize CK mode cap junk src S l l lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrU.f___fwritex) fc None m (seg_rom psegs)).
Proof.
  intros until lo. intros FC DST CAPE SRC LEN -> -> -> WEND W0 FIT SHI ST LO LO0 SPHI MI Fp0 SEPF SEPW1 SEPW2 SEPS1 SEPS2 SEPS3.
  pose proof (bytes_at_bound _ _ _ _ SRC) as BS.
  pose proof (munch_refl [(lo, bv_unsigned sp); (Fp + 40, Fp + 48); (wpos, wpos + l)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  unfold snfile_cells in FC.
  carve_frame 64%nat ST.
  do 5 step. do 4 step. do 4 step.
  if_cases Hw; zify_cond Hw. 1:{ exfalso. lia. }
  do 3 step.
  if_cases Hr; zify_cond Hr. 2:{ exfalso. rewrite land_W64, Z.mod_small in Hr by lia. lia. }
  do 3 step.
  pose proof (sx32_neg (Z_to_bv 64 0xffffffff)) as NEG. rewrite unsigned_lit in NEG by lia. rewrite Z.mod_small in NEG by lia.
  specialize (NEG ltac:(lia)).
  if_cases Hl; zify_cond Hl. 2:{ exfalso. lia. }
  eapply fwxsn_tail; [exact FR | exact FC | exact DST | lia | exact SRC | exact LEN | exact ST | lia | lia | exact MU | exact WM | exact MI | lia ..].
Qed.

(* ================================================================= *)
(** ** The out() obligation of the memory sink (F_printf_iface §1b [out_stmt3]) *)
(* ================================================================= *)
Lemma rw_CB_length : forall m A n (bs : list byte), rw_cells psegs m A [CB n bs] -> length bs = n.
Proof. intros m A n bs [[[H _] _] _]. exact H. Qed.

Lemma zb_firstn : forall n l, zb (firstn n l) = firstn n (zb l).
Proof. intros. unfold zb. rewrite firstn_map. reflexivity. Qed.

Lemma rw_cells_CB0 : forall m B, 0 <= B -> B <= 2^64 -> rw_cells psegs m B [CB 0 []].
Proof.
  intros m B H0 H1. split; [split|].
  - cbn. split; [reflexivity | exact I].
  - cbn [cells_bytes cbytes app]. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
  - cbn [cells_size csize Nat.add]. split; [lia|]. split; [lia|]. intros i Hi. lia.
Qed.

(** firstn over the flushed ++ (buffered ++ chunk) split, when the first part is whole or nothing follows *)
Lemma firstn_app_whole : forall (k K : nat) (fl rest : list byte),
  (k = length fl \/ (K = 0 /\ k <= length fl))%nat ->
  firstn (k + K) (fl ++ rest) = firstn k fl ++ firstn K rest.
Proof.
  intros k K fl rest [-> | [-> Hk]].
  - rewrite firstn_app. rewrite (firstn_all2 (n:=(length fl + K)%nat)) by lia. rewrite (firstn_all2 (n:=length fl)) by lia.
    replace (length fl + K - length fl)%nat with K by lia. reflexivity.
  - rewrite Nat.add_0_r, firstn_app. replace (k - length fl)%nat with 0%nat by lia. cbn [firstn]. rewrite app_nil_r. reflexivity.
Qed.

Section SnOut.
  Variables (Fp D n0 : Z) (vfrest : list cell) (modew : word).
  Let SINK := SINK_sn Fp D n0 vfrest modew.

  Theorem sn_out : out_stmt3 Fp (SN_B Fp) SN_BS D (SN_DS n0) SINK (TOPOK_sn Fp) OUT_sn.
  Proof.
    unfold out_stmt3, SN_B, SN_BS, SN_DS, SNSPAN, SNB_OFF, TOPOK_sn, VF_FRAME. intros until canary.
    intros HS BY RNG LB Ha1 Ha2 ST LO GLO SPHI TQ SSP MI DF DB DD D1 D2 D3 D4 D5.
    (* the caller (printf_core under vfprintf under vsnprintf) sits below vfprintf's frame: the FILE,
       the buffer span and the destination are all above sp, so DF DB DD hold by their right
       disjuncts and D2 follows from D3; the three source disjunctions are hidden from lia until used *)
    clear DF DB DD D2. hideH D1. hideH D3. hideH D4.
    destruct HS as (flushed & buffered & junkB & junkD & Eo & RNGo & LBuf & FC & BUF & CKD & VF & VFL & Hn0 & HD & HDhi & HFp & HFhi & SEP).
    cbv zeta in CKD. destruct CKD as [CKC DST].
    unfold SNB, SNCK, SNB_OFF, OUT_DEPTH, GLOBALS_TOP in *.
    remember (Z.min (zlength flushed) n0) as k eqn:Ek.
    assert (Hk : 0 <= k <= n0 /\ k <= zlength flushed) by (unfold zlength in *; destruct (Z.min_spec (Z.of_nat (length flushed)) n0) as [[? E]|[? E]]; rewrite E in Ek; lia).
    pose proof (rw_cells_bound _ _ _ _ DST) as BDb. cbn [cells_size csize Nat.add] in BDb.
    pose proof (rw_cells_bound _ _ _ _ BUF) as BBb. cbn [cells_size csize Nat.add] in BBb.
    pose proof (bytes_at_bound _ _ _ _ BY) as SB. rewrite zb_length in SB.
    pose proof (rw_CB_length _ _ _ _ (proj1 (proj1 (rw_cells_app psegs _ _ [_] _) BUF))) as LBF. rewrite zb_length in LBF.
    pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rsp.
    unfold zlength in *.
    remember (bv_unsigned a0) as S eqn:ES. remember (Z.of_nat (length bs)) as l eqn:El. remember (Z.of_nat (length buffered)) as p eqn:Ep.
    assert (Ea0 : a0 = Z_to_bv 64 S) by (rewrite ES, Z_to_bv_bv_unsigned; reflexivity).
    (* the abstract step: OUT_sn appends *)
    unfold OUT_sn. apply implM_upd.
    destruct (Z.le_gt_cases l (80 - p)) as [FIT | NOFIT].
    - (* the chunk fits the lent buffer: memcpy, wpos += l *)
      apply (proj1 (rw_cells_app psegs _ _ [_] _)) in BUF. destruct BUF as [BUF1 BUF2]. cbn [cells_size csize Nat.add] in BUF2. rewrite Nat.add_0_r in BUF2.
      assert (BUF2x : rw_cells psegs m (Fp - 352 + p) [CB (80 - length buffered)%nat junkB]).
      { match type of BUF2 with rw_cells _ _ ?a _ => replace (Fp - 352 + p)%Z with a by (rewrite ?zb_length; lia) end. exact BUF2. }
      clear BUF2.
      eapply evt_mono.
      { unfold hide in D1, D3.
        eapply (fwxsn_fit ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                 Fp (Z_to_bv 64 0) (Fp - 352 + 80) (Fp - 352 + p) (Fp - 352) (Fp - 352) 80 (Fp + 232) modew
                 (80 - length buffered)%nat junkB (zb bs) S l lo);
          rewrite ?zb_length; try eassumption; try lia.
        all: first [ exact BUF2x
                   | rewrite Ha1, El; reflexivity
                   | match goal with |- ?g => idtac "FITGOAL:" g end ]. }
      cbv beta. intros ms' P. unfold fwxsn_ret_post in P. unfold out_post3, SR3.
      destruct P as (y0 & y1 & y2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y3 & y4 & y5 & y6 & m' & -> & MU & WM & MI' & ST' & FC' & BUF2' & SRC').
      exists y0, y1, y2, (Z_to_bv 64 l), b1, b2, b3, b4, b5, b6, b7, y3, y4, y5, y6, m'.
      split. { rewrite El. reflexivity. }
      split. { eapply munch_weaken; [|exact MU]. unfold sub_fp. intros a Ha. cbn [outside] in Ha |- *. lia. }
      split; [exact WM|]. split; [exact MI'|]. split; [exact ST'|].
      split.
      { (* the sink with buffered ++ bs *)
        exists flushed, (buffered ++ bs), (skipn (length bs) junkB), junkD. unfold SNB, SNCK, SNB_OFF.
        split; [rewrite Eo; first [rewrite app_assoc; reflexivity | rewrite <- app_assoc; reflexivity | reflexivity] |].
        split; [apply Forall_app; split; [first [exact RNGo | rewrite Eo; exact RNGo | rewrite <- Eo; exact RNGo] | exact RNG]|].
        split; [unfold zlength; rewrite length_app; lia|].
        split. { unfold zlength. rewrite length_app. eapply (fun HH => HH). replace (Fp - 352 + Z.of_nat (length buffered + length bs))%Z with (Fp - 352 + p + l)%Z by lia. exact FC'. }
        split.
        { assert (B1 : rw_cells psegs m' (Fp - 352) [CB (length buffered) (zb buffered)]).
          { eapply rw_cells_transport; [exact BUF1 | exact MU | exact WM | cbn [disjoint_from cells_size csize Nat.add]; rewrite ?zb_length; lia]. }
          rewrite zb_length in BUF2'.
          lazymatch goal with |- rw_cells _ _ _ (?c1 :: ?rest) => change (c1 :: rest) with ([] ++ [c1] ++ rest) end.
          replace (CB (length (buffered ++ bs)) (zb (buffered ++ bs)))
            with (CB (cells_size [CB (length buffered) (zb buffered); CB (length bs) (zb bs)]) (cells_bytes [CB (length buffered) (zb buffered); CB (length bs) (zb bs)]))
            by (cbn [cells_size cells_bytes csize cbytes app]; rewrite Nat.add_0_r, app_nil_r, length_app, zb_app; reflexivity).
          apply rw_cells_merge. cbn [app].
          apply (proj2 (rw_cells_app psegs _ _ [_] _)). split; [exact B1|]. cbn [cells_size csize Nat.add]. rewrite Nat.add_0_r.
          replace (length (buffered ++ bs)) with (length buffered + length bs)%nat by (rewrite length_app; reflexivity).
          replace (80 - (length buffered + length bs))%nat with (80 - length buffered - length (zb bs))%nat by (rewrite zb_length; lia).
          rewrite !zb_length. eapply (fun HH => HH). replace (Fp - 352 + Z.of_nat (length buffered))%Z with (Fp - 352 + p)%Z by lia. rewrite ?zb_length in BUF2'. exact BUF2'. }
        split.
        { cbv zeta. unfold zlength. rewrite <- Ek. split.
          - eapply rw_cells_transport; [exact CKC | exact MU | exact WM | cbn [disjoint_from cells_size csize Nat.add]; lia].
          - eapply rw_cells_transport; [exact DST | exact MU | exact WM | cbn [disjoint_from cells_size csize Nat.add]; lia]. }
        split. { eapply rw_cells_transport; [exact VF | exact MU | exact WM | cbn [disjoint_from]; lia]. }
        unfold GLOBALS_TOP, SNB_OFF in *. repeat (split; [first [exact VFL | lia]|]). lia. }
      split.
      { destruct SSP as [S1 S2]. unfold ssp_cells, got_ssp, ssp_guard in *. split.
        - eapply rw_cells_transport; [exact S1 | exact MU | exact WM | cbn [disjoint_from cells_size csize Nat.add]; lia].
        - eapply rw_cells_transport; [exact S2 | exact MU | exact WM | cbn [disjoint_from cells_size csize Nat.add]; lia]. }
      first [exact SRC' | rewrite <- ES; exact SRC' | rewrite ES; exact SRC'].
    - (* no room: tail call sn_write, which flushes the buffered bytes and the chunk into the destination *)
      (* the destination: keep the k flushed bytes, hand [NUL slot ++ junk] to sn_write as one chunk *)
      apply (proj1 (rw_cells_app psegs _ _ [_] _)) in DST. destruct DST as [DSTk DREST]. cbn [cells_size csize Nat.add] in DREST. rewrite Nat.add_0_r in DREST.
      rewrite Z2Nat.id in DREST by lia.
      pose proof (rw_CB_length _ _ _ _ (proj2 (proj1 (rw_cells_app psegs _ _ [_] _) DREST))) as LJD.
      assert (DREST1 : rw_cells psegs m (D + k) [CB (Datatypes.S (Z.to_nat (n0 - k))) (Z_to_bv 8 0 :: junkD)]).
      { change [CB 1 [Z_to_bv 8 0]; CB (Z.to_nat (n0 - k)) junkD] with ([] ++ [CB 1 [Z_to_bv 8 0]; CB (Z.to_nat (n0 - k)) junkD] ++ []) in DREST.
        apply rw_cells_merge in DREST. cbn [cells_size cells_bytes csize cbytes app] in DREST. rewrite Nat.add_0_r, app_nil_r in DREST.
        replace (1 + Z.to_nat (n0 - k))%nat with (Datatypes.S (Z.to_nat (n0 - k))) in DREST by lia. exact DREST. }
      clear DREST.
      (* the buffered bytes as a byte string *)
      pose proof BUF as BUF0. apply (proj1 (rw_cells_app psegs _ _ [_] _)) in BUF0. destruct BUF0 as [BUF1 _].
      pose proof (rw_cells_bytes_at' _ _ _ _ BUF1) as PEND. cbn [cells_bytes cbytes app] in PEND. rewrite app_nil_r in PEND.
      (* 1. __fwritex up to the tail call *)
      eapply evt_cut.
      { eapply (fwxsn_nofit ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                 Fp (Z_to_bv 64 0) (Fp - 352 + 80) (Fp - 352 + p) (Fp - 352) (Fp - 352) 80 (Fp + 232) modew S l lo);
          try eassumption; try lia.
        all: first [ rewrite Ha1, El; reflexivity
                   | match goal with |- ?g => idtac "NOFITGOAL:" g end ]. }
      cbv beta. intros ms1 P1. unfold fwxsn_nofit_post in P1.
      destruct P1 as (u0 & u2 & c3 & c4 & c5 & c6 & c7 & u3 & u4 & u5 & u6 & m1 & -> & MU1 & WM1 & MI1 & ST1).
      assert (BY1 : bytes_at psegs m1 S (zb bs)).
      { unfold hide in D1. eapply bytes_at_transport; [exact BY | exact MU1 | cbn [disjoint_from]; rewrite zb_length; lia]. }
      clear BY.
      lazymatch type of MU1 with munch _ ?mm _ => transport_after_call psegs mm m1 MU1 WM1 end.
      (* 2. sn_write *)
      replace (Fp - 352 + p)%Z with (Fp - 352 + Z.of_nat (length buffered))%Z in FC by lia.
      eapply evt_mono.
      { eapply (sn_write_spec ra sp gp tp u0 (Z_to_bv 64 SN_WRITE) u2 s0 s1 (Z_to_bv 64 Fp) (Z_to_bv 64 S) (Z_to_bv 64 l) c3 c4 c5 c6 c7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F fc m1
                 Fp (D + k) (n0 - k) (Fp - 352) S l (Z_to_bv 64 0) modew (Fp - 352 + 80) 80 (zb buffered) (zb bs) (Z_to_bv 8 0 :: junkD) (Datatypes.S (Z.to_nat (n0 - k))) lo);
          unfold SNB_OFF, zlength; rewrite ?zb_length; try eassumption; try reflexivity; try lia.
        all: first [ right; exact BY1
                   | right; unfold hide in D1, D3, D4; split; [exact D1|]; split; [clear -D3; lia|clear -D4 Hk; lia]
                   | match goal with |- ?g => idtac "SNWGOAL:" g end ]. }
      cbv beta. intros ms2 P2. unfold sn_write_post in P2. cbv zeta in P2. unfold SNB_OFF in P2.
      destruct P2 as (v0 & v1 & v2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & m2 & -> & MU2 & WM2 & MI2 & ST2 & FC2 & CK2 & DST2 & PEND2 & CH2).
      unfold zlength in *. rewrite ?zb_length in CK2. rewrite ?zb_length in DST2.
      remember (Z.min (n0 - k) (Z.of_nat (length buffered) + l)) as K' eqn:EK'.
      assert (HK' : 0 <= K' <= n0 - k /\ K' <= p + l) by (destruct (Z.min_spec (n0 - k) (Z.of_nat (length buffered) + l)) as [[? E]|[? E]]; rewrite E in EK'; lia).
      assert (Ek' : Z.min (Z.of_nat (length flushed) + (p + l)) n0 = k + K').
      { destruct (Z.min_spec (Z.of_nat (length flushed)) n0) as [[? E]|[? E]]; rewrite E in Ek;
        destruct (Z.min_spec (n0 - k) (Z.of_nat (length buffered) + l)) as [[? E']|[? E']]; rewrite E' in EK';
        destruct (Z.min_spec (Z.of_nat (length flushed) + (p + l)) n0) as [[? E'']|[? E'']]; rewrite E''; lia. }
      unfold out_post3, SR3.
      exists v0, v1, v2, (Z_to_bv 64 l), e1, e2, e3, e4, e5, e6, e7, v3, v4, v5, v6, m2.
      split. { rewrite El. reflexivity. }
      split. { eapply munch_trans; [eapply munch_weaken; [|exact MU1] | eapply munch_weaken; [|exact MU2]]; unfold sub_fp; intros a Ha; cbn [outside] in Ha |- *; lia. }
      split; [eapply wmono_trans; [exact WM1 | exact WM2]|]. split; [exact MI2|]. split; [exact ST2|].
      split.
      { (* the sink: everything flushed, nothing buffered *)
        exists (flushed ++ (buffered ++ bs)), (@nil Z), (zb buffered ++ junkB), (skipn (Z.to_nat K') junkD). unfold SNB, SNCK, SNB_OFF. unfold zlength.
        split; [rewrite Eo, app_nil_r; first [rewrite app_assoc; reflexivity | rewrite <- app_assoc; reflexivity | reflexivity] |].
        split; [apply Forall_app; split; [first [exact RNGo | rewrite Eo; exact RNGo | rewrite <- Eo; exact RNGo] | exact RNG]|].
        split; [cbn; lia|].
        split. { cbn [length]. eapply (fun HH => HH). replace (Fp - 352 + Z.of_nat 0)%Z with (Fp - 352)%Z by lia. exact FC2. }
        split.
        { change (zb (@nil Z)) with (@nil byte). cbn [length Nat.sub].
          assert (BUF' : rw_cells psegs m2 (Fp - 352) [CB (length buffered) (zb buffered); CB (80 - length buffered) junkB]).
          { eapply rw_cells_transport; [ | exact MU2 | exact WM2 | cbn [disjoint_from cells_size csize Nat.add]; lia].
            match goal with H : rw_cells _ m1 (Fp - 352) [CB (length buffered) _; _] |- _ => exact H end. }
          change [CB (length buffered) (zb buffered); CB (80 - length buffered) junkB] with ([] ++ [CB (length buffered) (zb buffered); CB (80 - length buffered) junkB] ++ []) in BUF'.
          apply rw_cells_merge in BUF'. cbn [cells_size cells_bytes csize cbytes app] in BUF'. rewrite Nat.add_0_r, app_nil_r in BUF'.
          replace (length buffered + (80 - length buffered))%nat with 80%nat in BUF' by lia.
          apply (proj2 (rw_cells_app psegs _ _ [_] _)). split; [apply rw_cells_CB0; lia|]. cbn [cells_size csize Nat.add]. rewrite Z.add_0_r. exact BUF'. }
        split.
        { cbv zeta. rewrite !length_app. rewrite !Nat2Z.inj_add. rewrite <- El, <- Ep. replace (Z.of_nat (length flushed) + (p + l))%Z with (Z.of_nat (length flushed) + (p + l))%Z by lia.
          rewrite Ek'. split.
          - eapply (fun HH => HH). replace (D + (k + K'))%Z with (D + k + K')%Z by lia. replace (n0 - (k + K'))%Z with (n0 - k - K')%Z by lia. exact CK2.
          - (* the destination *)
            assert (DSTk' : rw_cells psegs m2 D [CB (Z.to_nat k) (zb (firstn (Z.to_nat k) flushed))]).
            { eapply rw_cells_transport; [ | exact MU2 | exact WM2 | cbn [disjoint_from cells_size csize Nat.add]; lia].
              match goal with H : rw_cells _ m1 D [CB (Z.to_nat k) _] |- _ => exact H end. }
            replace (Z.to_nat (k + K')) with (Z.to_nat k + Z.to_nat K')%nat by (clear - Hk HK'; lia).
            rewrite zb_firstn, zb_app, zb_app. rewrite (firstn_app_whole (Z.to_nat k) (Z.to_nat K') (zb flushed) (zb buffered ++ zb bs)) by (rewrite zb_length; lia).
            lazymatch goal with |- rw_cells _ _ D (?c1 :: ?rest) => change (c1 :: rest) with ([] ++ [c1] ++ rest) end.
            replace (CB (Z.to_nat k + Z.to_nat K') (firstn (Z.to_nat k) (zb flushed) ++ firstn (Z.to_nat K') (zb buffered ++ zb bs)))
              with (CB (cells_size [CB (Z.to_nat k) (firstn (Z.to_nat k) (zb flushed)); CB (Z.to_nat K') (firstn (Z.to_nat K') (zb buffered ++ zb bs))])
                       (cells_bytes [CB (Z.to_nat k) (firstn (Z.to_nat k) (zb flushed)); CB (Z.to_nat K') (firstn (Z.to_nat K') (zb buffered ++ zb bs))]))
              by (cbn [cells_size cells_bytes csize cbytes app]; rewrite Nat.add_0_r, app_nil_r; reflexivity).
            apply rw_cells_merge. cbn [app].
            apply (proj2 (rw_cells_app psegs _ _ [_] _)). split; [rewrite <- zb_firstn; exact DSTk'|]. cbn [cells_size csize Nat.add]. rewrite Nat.add_0_r, Z2Nat.id by lia.
            replace (Z.to_nat (n0 - (k + K'))) with (Datatypes.S (Z.to_nat (n0 - k)) - Datatypes.S (Z.to_nat K'))%nat by (clear - HK'; lia).
            replace (skipn (Z.to_nat K') junkD) with (skipn (Datatypes.S (Z.to_nat K')) (Z_to_bv 8 0 :: junkD)) by reflexivity.
            exact DST2. }
        split. { eapply rw_cells_transport; [ | exact MU2 | exact WM2 | cbn [disjoint_from]; lia]. match goal with H : rw_cells _ m1 (Fp - 272) vfrest |- _ => exact H end. }
        unfold GLOBALS_TOP, SNB_OFF in *. repeat (split; [first [exact VFL | lia]|]). lia. }
      split.
      { destruct SSP as [S1 S2]. unfold ssp_cells, got_ssp, ssp_guard in *.
        assert (MU12 : munch [(lo, bv_unsigned sp); (Fp + 232, Fp + 248); (D + k, D + k + (n0 - k) + 1); (Fp + 40, Fp + 48); (Fp + 56, Fp + 64)]%Z m m2).
        { eapply munch_trans; [eapply munch_weaken; [|exact MU1] | exact MU2]. unfold sub_fp; intros a Ha; cbn [outside] in Ha |- *; lia. }
        pose proof (wmono_trans _ _ _ _ WM1 WM2) as WM12. split.
        - eapply rw_cells_transport; [exact S1 | exact MU12 | exact WM12 | cbn [disjoint_from cells_size csize Nat.add]; lia].
        - eapply rw_cells_transport; [exact S2 | exact MU12 | exact WM12 | cbn [disjoint_from cells_size csize Nat.add]; lia]. }
      destruct CH2 as [L0 | BY2]; [exfalso; lia|]. first [exact BY2 | rewrite <- ES; exact BY2 | rewrite ES; exact BY2].
  Qed.
End SnOut.
