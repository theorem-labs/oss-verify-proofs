(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzReadM GzReadFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS GzCallP GzReadP ZliftSKitP GzDpostSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt GzStateRebuildP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Port Require RehostTac.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).
#[local] Abbreviation wz := (Z_to_bv 64).

 
Lemma pf_rw_cells_rebytes : forall (segs : list Segment) (m : mem) (A : Z) (cs cs' : list cell),
  rw_cells segs m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs -> rw_cells segs m A cs'.
Proof.
  intros segs m A cs cs' [[Hw Hb] Hwr] Hw' Heq. split; [split; [exact Hw'| rewrite Heq; exact Hb]|].
  rewrite <- (cells_bytes_length cs') by exact Hw'. rewrite Heq, (cells_bytes_length cs Hw). exact Hwr.
Qed.

Lemma pf_rw_cells_split2 : forall (segs : list Segment) (m : mem) (A : Z) (cs1 cs2 : list cell),
  rw_cells segs m A (cs1 ++ cs2) ->
  rw_cells segs m A cs1 /\ rw_cells segs m (A + Z.of_nat (cells_size cs1)) cs2.
Proof.
  intros segs m A cs1 cs2 [[Hwf Hb] Hw]. apply cells_wf_app in Hwf. destruct Hwf as [W1 W2].
  rewrite cells_bytes_app in Hb. apply bytes_at_app in Hb. destruct Hb as [B1 B2].
  rewrite (cells_bytes_length cs1 W1) in B2.
  rewrite cells_size_app, Nat2Z.inj_add in Hw. destruct Hw as (Hw0 & Hw1 & Hw2).
  split; (split; [split; assumption|]); unfold wr_at; (split; [lia|]); (split; [lia|]); intros i Hi.
  - apply Hw2. lia.
  - replace (A + Z.of_nat (cells_size cs1) + i) with (A + (Z.of_nat (cells_size cs1) + i)) by lia. apply Hw2. lia.
Qed.

Lemma pf_rw_cells_firstn : forall (segs : list Segment) (m : mem) (A : Z) (cs : list cell) (n : nat),
  rw_cells segs m A cs ->
  rw_cells segs m A (firstn n cs) /\ rw_cells segs m (A + Z.of_nat (cells_size (firstn n cs))) (skipn n cs).
Proof.
  intros segs m A cs n H. apply pf_rw_cells_split2. rewrite firstn_skipn. exact H.
Qed.

Lemma pf_pad16_parts : forall a b c d : list byte,
  length a = 4%nat -> length b = 4%nat -> length c = 4%nat -> length d = 4%nat ->
  firstn 4 (a ++ b ++ c ++ d) = a /\ firstn 4 (skipn 4 (a ++ b ++ c ++ d)) = b
  /\ firstn 4 (skipn 8 (a ++ b ++ c ++ d)) = c /\ firstn 4 (skipn 12 (a ++ b ++ c ++ d)) = d.
Proof.
  intros a b c d Ha Hb Hc Hd.
  destruct a as [|a0 [|a1 [|a2 [|a3 [|a4 a5]]]]]; cbn in Ha; try discriminate Ha.
  destruct b as [|b0 [|b1 [|b2 [|b3 [|b4 b5]]]]]; cbn in Hb; try discriminate Hb.
  destruct c as [|c0 [|c1 [|c2 [|c3 [|c4' c5]]]]]; cbn in Hc; try discriminate Hc.
  destruct d as [|d0 [|d1 [|d2 [|d3 [|d4 d5]]]]]; cbn in Hd; try discriminate Hd.
  cbn. repeat split.
Qed.



Lemma pf_head_of_cells : forall (segs : list Segment) (m : mem) (p : Z) (g : gzst)
    (pa ma ia oa nx st jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
  length pad1 = 4%nat -> length pad2 = 4%nat ->
  rw_cells segs m p (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  rw_cells segs m p
    (RehostTac.gz_head (gz_have g) (if gz_next_live g then oa + gz_next g else nx) (gz_pos g) (gz_mode g) (gz_fd g) pa
       (gz_size g) (gz_want g) ia oa (gz_direct g) (pick (gz_rd g) (gz_how g) hw) (pick (gz_rd g) (gz_start g) st)
       (pick (gz_rd g) (gz_eof g) ef) (gz_past g) (gz_level g) (gz_strategy g) (pick (negb (gz_rd g)) (gz_reset g) rs)
       (gz_skip g) 0 (gz_err g) ma
       (pad1 ++ le4 (wz (pick (gz_rd g) (gz_junk g) jk)) ++ le4 (wz (gz_again g)) ++ pad2)
       (le4 (wz (pick (negb (gz_rd g)) (gz_finish g) fn)))).
Proof.
  intros segs m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 L1 L2 HC.
  destruct (pf_rw_cells_firstn segs m p _ 26 HC) as [H1 _]. clear HC.
  unfold gz_cells in H1. cbn [firstn] in H1.
  destruct (pf_pad16_parts pad1 (le4 (wz (pick (gz_rd g) (gz_junk g) jk))) (le4 (wz (gz_again g))) pad2
              L1 (RehostTac.le4_length14 _) (RehostTac.le4_length14 _) L2) as (E1 & E2 & E3 & E4).
  apply (pf_rw_cells_rebytes segs m p _ _ H1).
  - unfold RehostTac.gz_head. rewrite E1, E2, E3, E4. cbn [cells_wf cell_wf].
    repeat split; first [assumption | reflexivity].
  - unfold RehostTac.gz_head. rewrite E1, E2, E3, E4. reflexivity.
Qed.

Lemma pf_rw_cells_join2 : forall (segs : list Segment) (m : mem) (A : Z) (cs1 cs2 : list cell),
  rw_cells segs m A cs1 -> rw_cells segs m (A + Z.of_nat (cells_size cs1)) cs2 -> rw_cells segs m A (cs1 ++ cs2).
Proof.
  intros segs m A cs1 cs2 [[W1 B1] (Ha0 & Ha1 & Ha2)] [[W2 B2] (Hb0 & Hb1 & Hb2)].
  split; [split|].
  - apply cells_wf_app. split; assumption.
  - rewrite cells_bytes_app. apply bytes_at_app. split; [exact B1|]. rewrite (cells_bytes_length cs1 W1). exact B2.
  - rewrite cells_size_app, Nat2Z.inj_add. unfold wr_at. split; [lia|]. split; [lia|]. intros i Hi.
    destruct (Z.lt_ge_cases i (Z.of_nat (cells_size cs1))) as [L|L]; [apply Ha2; lia|].
    replace (A + i) with (A + Z.of_nat (cells_size cs1) + (i - Z.of_nat (cells_size cs1))) by lia. apply Hb2. lia.
Qed.

 
Lemma pf_c8_bytes : forall bs : list byte, length bs = 8%nat -> cbytes (C8 (Z_to_bv 64 (bytes_le_to_Z bs))) = bs.
Proof. intros bs H. cbn [cbytes]. exact (GzDpostSeqP.gzpn_le8_inv bs H). Qed.

Lemma pf_zs_bytes : forall (ni ai no ao : Z) (q1 t1 q2 t2 r2 : list byte), length t1 = 8%nat -> length t2 = 8%nat ->
  cells_bytes (RehostTac.zs_head ni ai (bytes_le_to_Z t1) no ao (bytes_le_to_Z t2) q1 q2 ++ [CB 64 r2])
  = cells_bytes [c8 ni; c4 ai; CB 12 (q1 ++ t1); c8 no; c4 ao; CB 76 (q2 ++ t2 ++ r2)].
Proof.
  intros ni ai no ao q1 t1 q2 t2 r2 H1 H2.
  unfold RehostTac.zs_head, c8, c4. cbn [app cells_bytes].
  rewrite (pf_c8_bytes t1 H1), (pf_c8_bytes t2 H2). cbn [cbytes].
  rewrite !app_nil_r, <- !app_assoc. reflexivity.
Qed.

Lemma pf_zs_of_cells : forall (segs : list Segment) (m : mem) (A ni ai no ao : Z) (q1 t1 q2 t2 r2 : list byte),
  length q1 = 4%nat -> length t1 = 8%nat -> length q2 = 4%nat -> length t2 = 8%nat -> length r2 = 64%nat ->
  rw_cells segs m A [c8 ni; c4 ai; CB 12 (q1 ++ t1); c8 no; c4 ao; CB 76 (q2 ++ t2 ++ r2)] ->
  rw_cells segs m A (RehostTac.zs_head ni ai (bytes_le_to_Z t1) no ao (bytes_le_to_Z t2) q1 q2)
  /\ rw_cells segs m (A + 48) [CB 64 r2].
Proof.
  intros segs m A ni ai no ao q1 t1 q2 t2 r2 L1 L2 L3 L4 L5 HC.
  assert (H' : rw_cells segs m A (RehostTac.zs_head ni ai (bytes_le_to_Z t1) no ao (bytes_le_to_Z t2) q1 q2
                                  ++ [CB 64 r2])).
  { apply (pf_rw_cells_rebytes segs m A _ _ HC).
    - unfold RehostTac.zs_head. cbn [app cells_wf cell_wf]. repeat split; assumption.
    - apply pf_zs_bytes; assumption. }
  destruct (pf_rw_cells_split2 _ _ _ _ _ H') as [Z1 Z2]. split; [exact Z1|].
  unfold RehostTac.zs_head in Z2. cbn [cells_size csize] in Z2. exact Z2.
Qed.

Lemma pf_cells_of_zs : forall (segs : list Segment) (m : mem) (A ni ai no ao : Z) (q1 t1 q2 t2 r2 : list byte),
  length q1 = 4%nat -> length t1 = 8%nat -> length q2 = 4%nat -> length t2 = 8%nat -> length r2 = 64%nat ->
  rw_cells segs m A (RehostTac.zs_head ni ai (bytes_le_to_Z t1) no ao (bytes_le_to_Z t2) q1 q2) ->
  rw_cells segs m (A + 48) [CB 64 r2] ->
  rw_cells segs m A [c8 ni; c4 ai; CB 12 (q1 ++ t1); c8 no; c4 ao; CB 76 (q2 ++ t2 ++ r2)].
Proof.
  intros segs m A ni ai no ao q1 t1 q2 t2 r2 L1 L2 L3 L4 L5 Z1 Z2.
  assert (H' : rw_cells segs m A (RehostTac.zs_head ni ai (bytes_le_to_Z t1) no ao (bytes_le_to_Z t2) q1 q2
                                  ++ [CB 64 r2])).
  { apply pf_rw_cells_join2; [exact Z1|]. unfold RehostTac.zs_head. cbn [cells_size csize]. exact Z2. }
  apply (pf_rw_cells_rebytes segs m A _ _ H').
  - cbn [cells_wf cell_wf]. rewrite !length_app. repeat split; lia.
  - symmetry. apply pf_zs_bytes; assumption.
Qed.

 
Ltac pf_bool_split :=
  match goal with
  | |- context [Z.ltb ?a ?b] =>
      lazymatch a with context [match _ with true => _ | false => _ end] => fail | _ =>
      lazymatch b with context [match _ with true => _ | false => _ end] => fail | _ =>
      destruct (Z.ltb_spec a b) end end
  | |- context [Z.leb ?a ?b] =>
      lazymatch a with context [match _ with true => _ | false => _ end] => fail | _ =>
      lazymatch b with context [match _ with true => _ | false => _ end] => fail | _ =>
      destruct (Z.leb_spec a b) end end
  | |- context [Z.eqb ?a ?b] =>
      lazymatch a with context [match _ with true => _ | false => _ end] => fail | _ =>
      lazymatch b with context [match _ with true => _ | false => _ end] => fail | _ =>
      destruct (Z.eqb_spec a b) end end
  end.

Lemma pf_short_count_pos : forall m arg, 2 <= m -> 1 <= SysState.short_count m arg.
Proof.
  intros m arg Hm. unfold SysState.short_count. cbv zeta. rewrite ?Z.gtb_ltb.
  repeat (pf_bool_split; cbv beta iota). all: lia.
Qed.

Lemma pf_sys_read_neg : forall (s : SysState.sysS) (e fd n : Z) (bn : bool) (r e' : Z) (bs : list Z) (s' : SysState.sysS),
  0 <= n -> SysState.sys_read s e fd n bn = (r, e', bs, s') -> r < 0 -> r = -1 /\ 0 < e' < 4096.
Proof.
  intros s e fd n bn r e' bs s' Hn HR Hr. revert HR.
  unfold SysState.sys_read. destruct (SysState.tick s SysState.K_READ) as [en s1].
  destruct (SysState.desc_of s1 fd) as [d|].
  2: { intros HR. injection HR as <- <- _ _. unfold SysState.EBADF. lia. }
  cbv zeta. rewrite ?Z.gtb_ltb, ?Z.geb_leb.
  destruct bn; destruct (SysState.nonblock d); destruct (SysState.rw_overflows (SysState.d_off d) n).
   
  8: repeat (pf_bool_split; cbn [andb negb]).
  7: repeat (pf_bool_split; cbn [andb negb]).
  6: repeat (pf_bool_split; cbn [andb negb]).
  5: repeat (pf_bool_split; cbn [andb negb]).
  4: repeat (pf_bool_split; cbn [andb negb]).
  3: repeat (pf_bool_split; cbn [andb negb]).
  2: repeat (pf_bool_split; cbn [andb negb]).
  1: repeat (pf_bool_split; cbn [andb negb]).
   
  739-984: intros HR; injection HR as E1 E2 _ _; subst r e'.
  493-738: intros HR; injection HR as E1 E2 _ _; subst r e'.
  247-492: intros HR; injection HR as E1 E2 _ _; subst r e'.
  1-246: intros HR; injection HR as E1 E2 _ _; subst r e'.
  all: unfold SysState.EBADF, SysState.EFAULT, SysState.EINVAL, SysState.EIO, SysState.EINTR, SysState.EAGAIN,
         SysState.MAX_RW_COUNT in *.
  739-984: try lia.
  493-738: try lia.
  247-492: try lia.
  1-246: try lia.
  all: match goal with H : context [SysState.short_count ?m ?a] |- _ =>
         pose proof (pf_short_count_pos m a ltac:(lia)); lia end.
Qed.

 
Lemma pf_sys_read_nonneg : forall (s : SysState.sysS) (e fd n : Z) (bn : bool) (r e' : Z) (bs : list Z)
    (s' : SysState.sysS),
  SysState.sys_read s e fd n bn = (r, e', bs, s') -> 0 <= r -> e' = e.
Proof.
  intros s e fd n bn r e' bs s' HR Hr. revert HR.
  unfold SysState.sys_read. destruct (SysState.tick s SysState.K_READ) as [en s1].
  destruct (SysState.desc_of s1 fd) as [d|].
  2: { intros HR. injection HR as <- _ _ _. lia. }
  cbv zeta. rewrite ?Z.gtb_ltb, ?Z.geb_leb.
  destruct bn; destruct (SysState.nonblock d); destruct (SysState.rw_overflows (SysState.d_off d) n).
  8: repeat (pf_bool_split; cbn [andb negb]).
  7: repeat (pf_bool_split; cbn [andb negb]).
  6: repeat (pf_bool_split; cbn [andb negb]).
  5: repeat (pf_bool_split; cbn [andb negb]).
  4: repeat (pf_bool_split; cbn [andb negb]).
  3: repeat (pf_bool_split; cbn [andb negb]).
  2: repeat (pf_bool_split; cbn [andb negb]).
  1: repeat (pf_bool_split; cbn [andb negb]).
   
  739-984: intros HR; injection HR as E1 E2 _ _; subst r e'; first [reflexivity | lia].
  493-738: intros HR; injection HR as E1 E2 _ _; subst r e'; first [reflexivity | lia].
  247-492: intros HR; injection HR as E1 E2 _ _; subst r e'; first [reflexivity | lia].
  all: intros HR; injection HR as E1 E2 _ _; subst r e'; first [reflexivity | lia].
Qed.

Lemma pf_file_copy_out0 : forall (s : SysState.sysS) (pos : Z), SysState.file_copy_out s pos 0 = [].
Proof.
  intros s pos. unfold SysState.file_copy_out, SysState.zmin.
  destruct (Z.ltb_spec pos SysState.FILE_MAX) as [H1|H1].
  - destruct (Z.ltb_spec (SysState.FILE_MAX - pos) 0) as [H2|H2]; [lia|]. unfold SysState.slice. reflexivity.
  - unfold SysState.slice. reflexivity.
Qed.

Lemma pf_sys_read_nopos : forall (s : SysState.sysS) (e fd n : Z) (bn : bool) (r e' : Z) (bs : list Z)
    (s' : SysState.sysS),
  0 <= n -> SysState.sys_read s e fd n bn = (r, e', bs, s') -> r <= 0 -> bs = [].
Proof.
  intros s e fd n bn r e' bs s' Hn HR Hr. revert HR.
  unfold SysState.sys_read. destruct (SysState.tick s SysState.K_READ) as [en s1].
  destruct (SysState.desc_of s1 fd) as [d|].
  2: { intros HR. injection HR as _ _ <- _. reflexivity. }
  cbv zeta. rewrite ?Z.gtb_ltb, ?Z.geb_leb.
  destruct bn; destruct (SysState.nonblock d); destruct (SysState.rw_overflows (SysState.d_off d) n).
  8: repeat (pf_bool_split; cbn [andb negb]).
  7: repeat (pf_bool_split; cbn [andb negb]).
  6: repeat (pf_bool_split; cbn [andb negb]).
  5: repeat (pf_bool_split; cbn [andb negb]).
  4: repeat (pf_bool_split; cbn [andb negb]).
  3: repeat (pf_bool_split; cbn [andb negb]).
  2: repeat (pf_bool_split; cbn [andb negb]).
  1: repeat (pf_bool_split; cbn [andb negb]).
   
  739-984: intros HR; injection HR as E1 _ E3 _; subst r bs; try reflexivity.
  493-738: intros HR; injection HR as E1 _ E3 _; subst r bs; try reflexivity.
  247-492: intros HR; injection HR as E1 _ E3 _; subst r bs; try reflexivity.
  1-246: intros HR; injection HR as E1 _ E3 _; subst r bs; try reflexivity.
  all: unfold SysState.MAX_RW_COUNT in *.
  all: try (match goal with H : SysState.short_count ?m ?a <= 0 |- _ =>
              pose proof (pf_short_count_pos m a ltac:(lia)); lia end).
  all: match goal with |- SysState.file_copy_out _ _ ?k = [] => replace k with 0 by lia end.
  all: apply pf_file_copy_out0.
Qed.

Lemma pf_cb2 : forall (segs : list Segment) (m : mem) (B : Z) (a b : nat) (x y : list byte),
  rw_cells segs m B [CB a x; CB b y] -> rw_cells segs m B [CB (a + b) (x ++ y)].
Proof.
  intros segs m B a b x y H. pose proof H as [[W _] _]. cbn [cells_wf cell_wf] in W. destruct W as (Wx & Wy & _).
  apply (pf_rw_cells_rebytes segs m B _ _ H).
  - cbn [cells_wf cell_wf]. rewrite length_app. split; [lia | exact I].
  - cbn [cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
Qed.

Lemma pf_rw_cells_eq : forall (segs : list Segment) (m : mem) (A A' : Z) (cs cs' : list cell),
  rw_cells segs m A cs -> A = A' -> cs = cs' -> rw_cells segs m A' cs'.
Proof. intros segs m A A' cs cs' H E1 E2. subst. exact H. Qed.

 
Lemma pf_acc_grow : forall (segs : list Segment) (m : mem) (P : Z) (acc bs : list Z) (k : nat) (rest : list byte),
  rw_cells segs m P [CB (length acc) (zbytes acc)] ->
  rw_cells segs m (P + Z.of_nat (length acc))
    [CB (length bs) (map (Z_to_bv 8) bs); CB (k - length bs) (skipn (length bs) rest)] ->
  rw_cells segs m P [CB (length (acc ++ bs)) (zbytes (acc ++ bs))]
  /\ rw_cells segs m (P + Z.of_nat (length (acc ++ bs))) [CB (k - length bs) (skipn (length bs) rest)].
Proof.
  intros segs m P acc bs k rest H0 H1.
  destruct (pf_rw_cells_split2 segs m _ [CB (length bs) (map (Z_to_bv 8) bs)] _ H1) as [B1 B2].
  cbn [cells_size csize] in B2. rewrite Nat.add_0_r in B2.
  split.
  - assert (J : rw_cells segs m P ([CB (length acc) (zbytes acc)] ++ [CB (length bs) (map (Z_to_bv 8) bs)])).
    { apply pf_rw_cells_join2; [exact H0|]. cbn [cells_size csize]. rewrite Nat.add_0_r. exact B1. }
    cbn [app] in J. pose proof (pf_cb2 segs m P _ _ _ _ J) as J2.
    rewrite length_app. unfold zbytes in *. rewrite map_app. exact J2.
  - rewrite length_app, Nat2Z.inj_add, Z.add_assoc. exact B2.
Qed.

Lemma pf_rw_cells_nil : forall (segs : list Segment) (m : mem) (A : Z), 0 <= A <= 2 ^ 64 -> rw_cells segs m A [CB 0 []].
Proof.
  intros segs m A HA. split; [split|].
  - cbn [cells_wf cell_wf length]. split; [reflexivity | exact I].
  - cbn [cells_bytes cbytes app]. split; [lia|]. split; [cbn [length]; lia|]. intros i Hi. cbn [length] in Hi. lia.
  - cbn [cells_size csize Nat.add]. unfold wr_at. split; [lia|]. split; [lia|]. intros i Hi. lia.
Qed.

Lemma pf_cb_skip : forall (segs : list Segment) (m : mem) (A : Z) (k j : nat) (x : list byte),
  (j <= k)%nat -> rw_cells segs m A [CB k x] -> rw_cells segs m (A + Z.of_nat j) [CB (k - j) (skipn j x)].
Proof.
  intros segs m A k j x Hjk H.
  replace k with (j + (k - j))%nat in H by lia.
  pose proof H as [[W _] _]. cbn [cells_wf cell_wf] in W. destruct W as (Wx & _).
  assert (H2 : rw_cells segs m A ([CB j (firstn j x)] ++ [CB (k - j) (skipn j x)])).
  { apply (pf_rw_cells_rebytes segs m A _ _ H).
    - cbn [app cells_wf cell_wf]. rewrite length_firstn, length_skipn. repeat split; lia.
    - cbn [app cells_bytes cbytes]. rewrite !app_nil_r. apply firstn_skipn. }
  destruct (pf_rw_cells_split2 _ _ _ _ _ H2) as [_ H4]. cbn [cells_size csize] in H4. rewrite Nat.add_0_r in H4.
  exact H4.
Qed.

Lemma pf_split3 : forall (l : list byte), l = firstn 4 l ++ firstn 8 (skipn 4 l) ++ skipn 12 l.
Proof.
  intros l. replace (skipn 12 l) with (skipn 8 (skipn 4 l)) by (rewrite skipn_skipn; reflexivity).
  rewrite firstn_skipn, firstn_skipn. reflexivity.
Qed.

 
Lemma pf_implM_run : forall (A : Type) (model : GH -> SMG A) (r : A) (d : DS) (gs : ZHooksS.zgS) (st : PState)
    (Q : A * DS -> PState -> machine_state -> Prop) (ms : machine_state),
  model (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = Prog.MRet (r, gs) -> ZHooksS.gs_log gs = [] ->
  evt psegsS (Q (r, ZliftSKitP.zexit gs d) st) ms ->
  implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 model d) st Q ms.
Proof.
  intros A model r d gs st Q ms HR HL HE.
  apply (proj2 (ZliftSKitP.zliftS_unfold raw_malloc raw_free psegsS A ZHooksD.G0 model d r gs st Q ms HR)).
  rewrite HL. cbn [rev ZHooksD.replayD].
  change (implM psegsS (DslMonad.bindD (DslMonad.modifyD (ZliftSKitP.zexit gs)) (fun _ => DslMonad.retD r) d) st Q ms).
  apply ZcLift.implMD_modify_l. exact HE.
Qed.

 
Lemma pf_cb_take : forall (segs : list Segment) (m : mem) (A : Z) (k j : nat) (x : list byte),
  (j <= k)%nat -> rw_cells segs m A [CB k x] -> rw_cells segs m A [CB j (firstn j x)].
Proof.
  intros segs m A k j x Hjk H.
  replace k with (j + (k - j))%nat in H by lia.
  pose proof H as [[W _] _]. cbn [cells_wf cell_wf] in W. destruct W as (Wx & _).
  assert (H2 : rw_cells segs m A ([CB j (firstn j x)] ++ [CB (k - j) (skipn j x)])).
  { apply (pf_rw_cells_rebytes segs m A _ _ H).
    - cbn [app cells_wf cell_wf]. rewrite length_firstn, length_skipn. repeat split; lia.
    - cbn [app cells_bytes cbytes]. rewrite !app_nil_r. apply firstn_skipn. }
  exact (proj1 (pf_rw_cells_split2 _ _ _ _ _ H2)).
Qed.

Lemma pf_firstn_nth_error : forall (A : Type) (l l' : list A) (k : nat), length l' = k -> (k <= length l)%nat ->
  (forall j, (j < k)%nat -> nth_error l j = nth_error l' j) -> firstn k l = l'.
Proof.
  intros A l l'. revert l. induction l' as [|x l' IH]; intros l k E Hk H; cbn in E; subst k; [reflexivity|].
  destruct l as [|y l]; [cbn in Hk; lia|]. cbn [firstn].
  pose proof (H 0%nat ltac:(lia)) as H0. cbn in H0. injection H0 as ->. f_equal.
  apply IH; [reflexivity | cbn in Hk; lia |]. intros j Hj. exact (H (S j) ltac:(lia)).
Qed.

Lemma pf_upd_at_bytes : forall (l : list Z) (i : nat) (v : Z), Forall (fun c => 0 <= c < 256) l -> 0 <= v < 256 ->
  Forall (fun c => 0 <= c < 256) (GzReadM.upd_at l i v).
Proof.
  induction l as [|h t IH]; intros i v Hl Hv; [constructor|].
  destruct i as [|k]; cbn [GzReadM.upd_at]; inversion Hl; subst.
  - constructor; assumption.
  - constructor; [assumption| apply IH; assumption].
Qed.

Lemma pf_nth_bytes : forall (l : list Z) (i : nat), Forall (fun c => 0 <= c < 256) l -> 0 <= nth i l 0 < 256.
Proof.
  intros l i Hl. destruct (Nat.lt_ge_cases i (length l)) as [Hi|Hi].
  - rewrite Forall_forall in Hl. apply Hl. apply nth_In. exact Hi.
  - rewrite nth_overflow by exact Hi. lia.
Qed.

Lemma pf_fwd_copy_bytes : forall (n : nat) (l : list Z) (s d : nat), Forall (fun c => 0 <= c < 256) l ->
  Forall (fun c => 0 <= c < 256) (GzReadM.fwd_copy l s d n).
Proof.
  induction n as [|k IH]; intros l s d Hl; cbn [GzReadM.fwd_copy]; [exact Hl|].
  apply IH. apply pf_upd_at_bytes; [exact Hl| apply pf_nth_bytes; exact Hl].
Qed.

Lemma pf_ii_bytes : forall (g : gzst) (ii : list Z), Forall (fun c => 0 <= c < 256) ii ->
  Forall (fun c => 0 <= c < 256) (GzReadFacts.gz_avail_ii g ii).
Proof.
  intros g ii H. unfold GzReadFacts.gz_avail_ii.
  destruct (gz_avail_in g =? 0); [exact H|].
  destruct (gz_next_in g) as [q|q]; cbv beta iota; try (destruct (q =? 0));
    first [exact H | apply pf_fwd_copy_bytes; exact H].
Qed.

Lemma pf_write_at_bytes : forall (bs l : list Z) (i : nat), Forall (fun c => 0 <= c < 256) l ->
  Forall (fun c => 0 <= c < 256) bs -> Forall (fun c => 0 <= c < 256) (GzReadM.write_at l i bs).
Proof.
  induction bs as [|b r IH]; intros l i Hl Hb; cbn [GzReadM.write_at]; [exact Hl|].
  inversion Hb; subst. apply IH; [apply pf_upd_at_bytes; assumption | assumption].
Qed.

 
Lemma pf_pad0_ag4 : forall (v : Z) (a b c d : list byte), length a = 4%nat -> length b = 4%nat -> length c = 4%nat ->
  RehostTac.pad0_ag v (a ++ b ++ c ++ d) = a ++ b ++ le4 (wz v) ++ d.
Proof.
  intros v a b c d Ha Hb Hc.
  destruct a as [|a0 [|a1 [|a2 [|a3 [|a4 a5]]]]]; cbn in Ha; try discriminate Ha.
  destruct b as [|b0 [|b1 [|b2 [|b3 [|b4 b5]]]]]; cbn in Hb; try discriminate Hb.
  destruct c as [|c0 [|c1 [|c2 [|c3 [|c4' c5]]]]]; cbn in Hc; try discriminate Hc.
  reflexivity.
Qed.

 
Lemma pf_head_back : forall (segs : list Segment) (m : mem) (p : Z) (g : gzst)
    (pa ma ia oa nx st jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte)
    (have nxt pos mode fd size want direct how start eof past level strategy reset skip err : Z) (bj ba bf : list byte),
  length pad1 = 4%nat -> length pad2 = 4%nat ->
  have = gz_have g -> nxt = (if gz_next_live g then oa + gz_next g else nx) -> pos = gz_pos g -> mode = gz_mode g ->
  fd = gz_fd g -> size = gz_size g -> want = gz_want g -> direct = gz_direct g ->
  how = pick (gz_rd g) (gz_how g) hw -> start = pick (gz_rd g) (gz_start g) st ->
  eof = pick (gz_rd g) (gz_eof g) ef -> past = gz_past g -> level = gz_level g -> strategy = gz_strategy g ->
  reset = pick (negb (gz_rd g)) (gz_reset g) rs -> skip = gz_skip g -> err = gz_err g ->
  bj = le4 (wz (pick (gz_rd g) (gz_junk g) jk)) -> ba = le4 (wz (gz_again g)) ->
  bf = le4 (wz (pick (negb (gz_rd g)) (gz_finish g) fn)) ->
  rw_cells segs m p (RehostTac.gz_head have nxt pos mode fd pa size want ia oa direct how start eof past level strategy
                       reset skip 0 err ma (pad1 ++ bj ++ ba ++ pad2) bf) ->
  rw_cells segs m p (firstn 26 (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)).
Proof.
  intros segs m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 have nxt pos mode fd size want direct how
    start eof past level strategy reset skip err bj ba bf L1 L2 E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15 E16
    E17 E18 E19 E20 H.
  subst.
  destruct (pf_pad16_parts pad1 (le4 (wz (pick (gz_rd g) (gz_junk g) jk))) (le4 (wz (gz_again g))) pad2
              L1 (RehostTac.le4_length14 _) (RehostTac.le4_length14 _) L2) as (P1 & P2 & P3 & P4).
  apply (pf_rw_cells_rebytes segs m p _ _ H).
  - unfold gz_cells. cbn [firstn cells_wf cell_wf]. repeat split; first [assumption | reflexivity].
  - unfold gz_cells, RehostTac.gz_head. cbn [firstn]. rewrite P1, P2, P3, P4. reflexivity.
Qed.

 
Lemma pf_implM_ret : forall (A : Type) (model : GH -> SMG A) (r : A) (d : DS) (st : PState)
    (Q : A * DS -> PState -> machine_state -> Prop) (ms : machine_state),
  model (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = Prog.MRet (r, ZHooksS.gs0 d) ->
  evt psegsS (Q (r, d) st) ms ->
  implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 model d) st Q ms.
Proof.
  intros A model r d st Q ms HR HE.
  apply (proj2 (ZliftSKitP.zliftS_unfold raw_malloc raw_free psegsS A ZHooksD.G0 model d r (ZHooksS.gs0 d) st Q ms HR)).
  cbn [ZHooksS.gs_log ZHooksS.gs0 rev ZHooksD.replayD].
  change (implM psegsS (DslMonad.bindD (DslMonad.modifyD (ZliftSKitP.zexit (ZHooksS.gs0 d)))
                           (fun _ => DslMonad.retD r) d) st Q ms).
  apply ZcLift.implMD_modify_l. rewrite ZliftSKitP.zexit_gs0. exact HE.
Qed.

 
Section LoadWalkPost.
  Context {rc : runConstT}.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Hypothesis GZ_RHEAP_BELOW : @GzCallP.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis GZ_SCHED_FRAME : GzCallP.GZ_SCHED_FRAME psegsS sched_rep sched_fp.
  Hypothesis GZ_SCHED_BELOW : @GzCallP.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis FDH : GZ_DEFREP_HEAP_FRAME psegsS gz_defrep.
  Hypothesis FIH : GZ_INFREP_HEAP_FRAME psegsS gz_infrep.
  Hypothesis GZ_HEAP_APART_XSYS : GzCallP.GZ_HEAP_APART_XSYS AddrPS.d_fabsent RHEAP sched_fp RATPS.
  Hypothesis GZ_RHEAP_TSYS : GzCallP.GZ_RHEAP_TSYS psegsS AddrPS.d_fabsent RHEAP RATPS.
  Hypothesis GZ_RAUXV_TSYS : GzCallP.GZ_RAUXV_TSYS psegsS AddrPS.d_fabsent RHEAP rauxv_okS RATPS.
  Hypothesis GZ_RPRES_X : GzCallP.GZ_RPRES_X psegsS rpresS.
  Hypothesis GZ_SCHED_APART_TSYS : GzCallP.GZ_SCHED_APART_TSYS AddrPS.d_fabsent sched_fp RATPS.
  Hypothesis GZ_SCHED_DSTATE : GzCallP.GZ_SCHED_DSTATE sched_rep.
  Hypothesis GZ_TSYS_BELOW : GzCallP.GZ_TSYS_BELOW AddrPS.d_fabsent RATPS.

  

  Lemma pf_post : forall (D TICKS : Z) (m mF : mem) (st : PState) (d : DS) (LB LBL : list block) (ra sp : word)
      (fc : bv 32) (lo B : Z) (gh : ZHooksS.zgS) (X : Z -> Prop),
    0 <= D ->
    GzCallP.gz_call_pre psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D TICKS m st d LB LBL
      ra sp (Z_to_bv 64 RATPS) fc lo B ->
    (forall a, X a -> GzCallP.gz_in_blks (LB ++ LBL) a) ->
    (forall x : word, ~ (lo <= bv_unsigned x < bv_unsigned sp) -> ~ X (bv_unsigned x) ->
       ~ GzCallP.gz_tsys AddrPS.d_fabsent (Z_to_bv 64 RATPS) (bv_unsigned x) -> mF x = m x) ->
    Frame.wmono psegsS m mF -> mem_inv psegsS mF -> stk psegsS mF lo (bv_unsigned sp) ->
    TrampSysStmt.sys_cells psegsS AddrPS.d_fabsent mF (ZHooksS.gs_sys gh) ->
    rw_cells psegsS mF (errno_addr (Z_to_bv 64 RATPS)) [C4 (Z_to_bv 64 (ZHooksS.gs_errno gh))] ->
    ZHooksS.gs_tick gh = DState.d_alloc_n d -> ZHooksS.gs_sched32 gh = DState.d_sched32 d ->
    ZHooksS.gs_cfg gh = DState.d_cfg d ->
    GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp
      (Z_to_bv 64 RATPS) LB LBL X lo m st (ZliftSKitP.zexit gh d) mF LBL fc B.
  Proof using rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S GZ_RHEAP_BELOW GZ_SCHED_FRAME
    GZ_SCHED_BELOW GZ_HEAP_APART_XSYS GZ_RHEAP_TSYS GZ_RAUXV_TSYS GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_DSTATE
    GZ_TSYS_BELOW.
    intros D TICKS m mF st d LB LBL ra sp fc lo B gh X HD0 Hpre HX MU WM MI STK SC ER E1 E2 E3.
    destruct Hpre as (Hdpre & Hxpre).
    destruct Hdpre as (HR & HL & HND & HAUX & HSPB & HSYSP & HERRP & HSCH & HATOP & HBRK).
    destruct HSYSP as (_ & _ & HLOD & _ & _ & _).
    destruct Hxpre as (HTPE & HSP16 & HRA2 & HFRM & HB47 & HPRL & HLOC & HSCHB & HAN0 & HANT & HCFG & HIDS).
    destruct (ZliftSKitP.zexit_fields gh d) as (F1 & F2 & F3 & F4 & F5 & F6 & _).
    assert (BLW : forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP)
      by (intros k Hk; exact (proj2 (proj2 (GZ_RHEAP_BELOW _ _ _ _ HR Hk)))).
    assert (XB : forall a, X a -> a < ATOP).
    { intros a Ha. destruct (HX a Ha) as (k & Hk & Hr). pose proof (BLW k Hk). lia. }
    assert (AGR : forall x : word, bv_unsigned x < ATOP -> ~ GzCallP.gz_in_blks (LB ++ LBL) (bv_unsigned x) ->
                  ~ GzCallP.gz_tsys AddrPS.d_fabsent (Z_to_bv 64 RATPS) (bv_unsigned x) -> mF x = m x).
    { intros x Hx Hb Ht. apply MU; [lia | intros HXx; exact (Hb (HX _ HXx)) | exact Ht]. }
    unfold GzCallP.gz_call_post, GzCallP.gz_dpost, GzCallP.gz_xpost.
    split; [| split; [exact (conj HFRM HBRK)| rewrite F4, F3, E1; exact (conj HND HIDS)]].
    split; [exact MI|]. split; [exact STK|].
    split.
    { eapply GZ_RAUXV_TSYS; [exact HAUX| exact HR| exact WM|].
      intros x [(Hx & Hb & Ht)|Hx]; [exact (AGR x Hx Hb Ht)|].
      apply MU; [lia| intros HXx; pose proof (XB _ HXx); lia|].
      intros Ht. pose proof (GZ_TSYS_BELOW _ Ht). lia. }
    split. { eapply GZ_RHEAP_TSYS; [exact HR| exact WM|]. exact AGR. }
    split. { rewrite F4. exact HL. }
    split.
    { eapply GZ_RPRES_X; [exact HATOP| exact BLW| exact WM|].
      intros x Hlo Hn. apply MU; [exact Hlo| intros HXx; apply Hn; left; exact HXx|].
      intros Ht. apply Hn. right. destruct Ht as [Ht|Ht]; [left; exact Ht| right; left; exact Ht]. }
    split. { rewrite F1. exact SC. }
    split. { rewrite F2. exact ER. }
    split.
    { eapply GZ_SCHED_DSTATE; [| rewrite F5; reflexivity | rewrite F3; exact E1 | rewrite F6; reflexivity].
      eapply GZ_SCHED_FRAME; [exact HSCH| exact WM|].
      intros x Hx. pose proof (GZ_SCHED_BELOW _ Hx) as Hxb. apply AGR; [lia| |exact (GZ_SCHED_APART_TSYS _ Hx)].
      intros Hb. apply (GZ_HEAP_APART_XSYS _ _ _ _ HR Hb). right. right. exact Hx. }
    intros k Hk. left. exact Hk.
  Qed.

  

  Lemma pf_rep_refill : forall (m mF : mem) (L : N -> option block) (p : Z) (g gF : gzst)
      (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (bi : N) (ii ii2 : list Z),
    blk_is L (gz_self g) p 248 ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    gzrest psegsS gz_defrep gz_infrep m L p g pa ma ia oa ->
    (gz_bufs g = false -> gz_in g = None /\ gz_out g = None) ->
    (gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE) ->
    gz_apart L g p ->
    gz_in g = Some (bi, ii) ->
    gz_self gF = gz_self g -> gz_path_blk gF = gz_path_blk g -> gz_path gF = gz_path g -> gz_in gF = Some (bi, ii2) ->
    gz_out gF = gz_out g -> gz_strm gF = gz_strm g -> gz_msg gF = gz_msg g -> gz_mode gF = gz_mode g ->
    gz_size gF = gz_size g -> gz_out_live gF = gz_out_live g -> gz_err gF = gz_err g ->
    gz_ranges gF ->
    Frame.wmono psegsS m mF ->
    (forall a, (p <= a < p + 248 \/ gz_blks_fp L (gz_owned (gz_set_in None g)) a) -> ~ gz_state_w p a ->
       mF (wa a) = m (wa a)) ->
    rw_cells psegsS mF p (gz_cells gF pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    buf_ok psegsS mF L (gz_in gF) ia (fst (gz_in_live gF)) (snd (gz_in_live gF)) ->
    gzrep psegsS gz_defrep gz_infrep mF L p gF.
  Proof using gz_defrep gz_infrep FDH FIH.
    intros m mF L p g gF pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 bi ii ii2 Hself L1 L2 L3 L4
      Hrest Hbf Hmd Hap Hin E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 Hrg WM Ha HC HB.
    set (g0 := gz_set_in None g).
    assert (R0 : gzrest psegsS gz_defrep gz_infrep m L p g0 pa ma ia oa).
    { destruct Hrest as (Hpb & Hpc & Hmsg & Hbuf & Hst). split; [exact Hpb|]. split; [exact Hpc|].
      split; [exact Hmsg|]. split; [| exact Hst].
      intros Hb. destruct (Hbuf Hb) as [_ Ho]. split; [exact I | exact Ho]. }
    assert (OW0 : forall b, In b (gz_owned g0) -> In b (gz_owned g)).
    { intros b Hb. unfold g0, gz_owned, gz_blks in *. cbn [tl app gz_set_in gz_in gz_out gz_msg gz_strm gz_path_blk]
        in Hb |- *.
      rewrite Hin. destruct Hb as [Hb|Hb]; [left; exact Hb| right; apply in_or_app; right; exact Hb]. }
    assert (AP0 : gz_apart L g0 p) by (intros b k Hb Hk; exact (Hap b k (OW0 b Hb) Hk)).
    pose proof (GzStateRebuildP.gzrest_munch_fp psegsS gz_defrep gz_infrep m mF L p g0 pa ma ia oa FDH FIH R0 AP0 WM Ha)
      as RF.
    destruct RF as (Fpb & Fpc & Fmsg & Fbuf & Fst).
    assert (OWF : forall b, In b (gz_owned gF) -> In b (gz_owned g)).
    { intros b Hb. unfold gz_owned, gz_blks in *. rewrite E2, E4, E5, E6, E7 in Hb. rewrite Hin. exact Hb. }
    assert (BF : gz_bufs gF = gz_bufs g) by (unfold gz_bufs; rewrite E9; reflexivity).
    exists pa, ma, ia, oa, nx, st0, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    split; [rewrite E1; exact Hself|]. split; [exact HC|].
    split; [exact L1|]. split; [exact L2|]. split; [exact L3|]. split; [exact L4|].
    split; [exact Hrg|].
    split.
    { split; [rewrite E2, E3; exact Fpb|]. split; [rewrite E3; exact Fpc|].
      split; [unfold msg_ok in *; rewrite E7, E11; exact Fmsg|].
      split; [| unfold gz_strm_ok in *; rewrite E6; exact Fst].
      intros Hb. rewrite BF in Hb. destruct (Fbuf Hb) as [_ Fo]. split; [exact HB|]. rewrite E5, E10. exact Fo. }
    split; [intros Hb; rewrite BF in Hb; destruct (Hbf Hb) as [Hn _]; rewrite Hin in Hn; discriminate|].
    split; [rewrite E8; exact Hmd|].
    intros b k Hb Hk. exact (Hap b k (OWF b Hb) Hk).
  Qed.

   
  Lemma pf_blk_apart_xsys : forall (st : PState) (LB : list block) (m : mem) (k : block) (lo' hi' : Z),
    RHEAP st LB m -> In k LB -> 0 < blk_size k -> lo' < hi' ->
    (forall a, lo' <= a < hi' -> GzCallP.gz_xsys AddrPS.d_fabsent sched_fp (Z_to_bv 64 RATPS) a) ->
    blk_addr k + blk_size k <= lo' \/ hi' <= blk_addr k.
  Proof using RHEAP sched_fp RATPS GZ_HEAP_APART_XSYS.
    intros st LB m k lo' hi' HR Hk Hs Hlh Hx.
    destruct (Z_le_gt_dec (blk_addr k + blk_size k) lo') as [H|H]; [left; exact H|].
    destruct (Z_le_gt_dec hi' (blk_addr k)) as [H'|H']; [right; exact H'|]. exfalso.
    apply (GZ_HEAP_APART_XSYS st LB m (Z.max (blk_addr k) lo') HR); [exists k; split; [exact Hk| lia] | apply Hx; lia].
  Qed.

   
  Lemma pf_rep_munch : forall (m m' : mem) (L : N -> option block) (p : Z) (g : gzst) (st : PState) (LB : list block)
      (q h : Z),
    ATOP <= q -> q <= 2 ^ 64 -> RHEAP st LB m -> GzStateP.gz_in_heap L g LB ->
    GzReadP.rep psegsS gz_defrep gz_infrep m L p g ->
    Frame.munch [(q, h)] m m' -> Frame.wmono psegsS m m' ->
    GzReadP.rep psegsS gz_defrep gz_infrep m' L p g.
  Proof using rc RHEAP gz_defrep gz_infrep GZ_RHEAP_BELOW FDH FIH.
    intros m m' L p g st LB q h HQ HQ64 HR HIH Hrep MU WM.
    pose proof Hrep as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hself & _).
    assert (HPB : 0 <= p /\ p + 248 <= ATOP).
    { destruct HIH as (_ & HIN & _).
      destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k0 & Hk & Hin).
      destruct Hself as (k' & Hk' & Ha & Hsz). rewrite Hk in Hk'. injection Hk' as <-.
      pose proof (GZ_RHEAP_BELOW st LB m k0 HR Hin) as (HA0 & _ & HBk). lia. }
    assert (UFP : forall a, gzfp L p g a -> m' (wa a) = m (wa a)).
    { intros a Ha.
      assert (HB : 0 <= a < ATOP).
      { destruct Ha as [Ha | (b & k0 & Hb & Hbs & Hk & Ha)]; [lia|].
        destruct HIH as (_ & HIN & _). destruct (HIN b Hb) as (k' & Hk' & Hin). rewrite Hk in Hk'. injection Hk' as <-.
        pose proof (GZ_RHEAP_BELOW st LB m k0 HR Hin) as (HA0 & _ & HBk). lia. }
      apply MU. rewrite wa_unsigned by lia. cbn [Frame.outside]. split; [lia | exact I]. }
    exact (gzrep_agree psegsS gz_defrep gz_infrep m m' L L p g FDH FIH Hrep WM (fun _ _ => eq_refl) UFP).
  Qed.
End LoadWalkPost.
