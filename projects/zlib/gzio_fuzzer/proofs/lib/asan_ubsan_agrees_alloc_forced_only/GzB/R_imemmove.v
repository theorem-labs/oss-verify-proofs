(* SPDX-License-Identifier: MIT *)
                                                  
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Arr Bytes ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import I_qck.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).

Definition e_imemmove : Z := 0x69a50.

Lemma firstn_S_nth : forall {X} (l : list X) k x, nth_error l k = Some x -> firstn (S k) l = firstn k l ++ [x].
Proof.
  intros X l. induction l as [|y l IH]; intros [|k] x H; cbn in H; try discriminate.
  - injection H as <-. reflexivity.
  - cbn [firstn]. rewrite (IH k x H). reflexivity.
Qed.

(* internal_memmove's post: dst holds the source's bytes, only [d, d + n) changed, a0 = d *)
Definition imm_post (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (d : Z) (src : list byte) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists (a1' a2' a3' a4' : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 d) a1' a2' a3' a4' a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch [(d, d + Z.of_nat (length src))] m0 m' /\ wmono bsegs m0 m' /\ mem_inv bsegs m' /\ bytes_at bsegs m' d src.

Section Fwd.
Variables (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
          (F : bvmap 5 word) (fc : bv 32) (m : mem) (src : list byte) (d s : Z).
Notation n := (Z.of_nat (length src)).
Hypothesis Hds : d < s.
Hypothesis AB : 0 <= d /\ s + n <= 2^47 /\ 0 < n.
Local Notation POST := (imm_post ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc d src m).

Lemma imm_fwd_loop : forall K (P : Z) m1 dbs a4,
  Z.to_nat (n - P) = K -> 0 <= P < n ->
  u8arr bsegs m1 d dbs -> length dbs = length src -> firstn (Z.to_nat P) dbs = firstn (Z.to_nat P) src ->
  bytes_at bsegs m1 (s + P) (skipn (Z.to_nat P) src) -> mem_inv bsegs m1 -> munch [(d, d + n)] m m1 -> wmono bsegs m m1 ->
  evt bsegs POST
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 d) (Z_to_bv 64 (s + P)) (Z_to_bv 64 (d + n)) (Z_to_bv 64 (d + P)) a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x69a60) fc None m1 (seg_rom bsegs)).
Proof using Hds AB.
  induction K as [K IH] using lt_wf_ind; intros P m1 dbs a4 HK HP DST DL CP SRC MI MU WM.
  assert (LS : length (skipn (Z.to_nat P) src) = (length src - Z.to_nat P)%nat) by apply length_skipn.
  destruct (skipn (Z.to_nat P) src) as [|b rest] eqn:ES; [cbn in LS; lia|].
  change (b :: rest) with ([b] ++ rest) in SRC. apply bytes_at_app in SRC as [SB SR]. cbn [length] in SR.
  pose proof (ro_C1_of_bytes _ _ _ SB) as CB.
  pose proof (ro_cells_read_at bsegs m1 (s + P) [C1 b] 0 (C1 b) 1 (Z_to_bv 64 (s + P)) CB eq_refl eq_refl
                ltac:(unfold wa; f_equal; lia)) as HR. cbn [cbytes] in HR. clear CB.
  assert (SOK : store_ok bsegs m1 (wa (d + P)) 1 = true) by (apply (u8arr_store_ok bsegs m1 d dbs P); [exact DST| rewrite DL; lia| reflexivity]).
  assert (EUs : bv_unsigned (Z_to_bv 64 (s + P)) = s + P) by (apply unsigned_lit; lia).
  assert (EUd : bv_unsigned (Z_to_bv 64 (d + P)) = d + P) by (apply unsigned_lit; lia).
  assert (EUn : bv_unsigned (Z_to_bv 64 (d + n)) = d + n) by (apply unsigned_lit; lia).
  assert (EUs1 : bv_unsigned (Z_to_bv 64 (s + P + 1)) = s + P + 1) by (apply unsigned_lit; lia).
  assert (EUd1 : bv_unsigned (Z_to_bv 64 (d + P + 1)) = d + P + 1) by (apply unsigned_lit; lia).
  step. step.
  rewrite le1_zxb.
  assert (Hnth : nth_error src (Z.to_nat P) = Some b).
  { rewrite <- (firstn_skipn (Z.to_nat P) src), ES. rewrite nth_error_app2; rewrite length_firstn; [|lia].
    replace (Z.to_nat P - Init.Nat.min (Z.to_nat P) (length src))%nat with 0%nat by lia. reflexivity. }
  assert (DST2 : u8arr bsegs (write_to_mem m1 (Z_to_bv 64 (d + P)) [b]) d (upd dbs (Z.to_nat P) b))
    by (apply (u8arr_write bsegs m1 d dbs P b DST); rewrite DL; lia).
  assert (SR2 : bytes_at bsegs (write_to_mem m1 (Z_to_bv 64 (d + P)) [b]) (s + P + 1) rest).
  { change (Z_to_bv 64 (d + P)) with (wa (d + P)). apply bytes_at_write_other; [exact SR| lia| cbn; lia| cbn; lia]. }
  assert (MI2 : mem_inv bsegs (write_to_mem m1 (Z_to_bv 64 (d + P)) [b]))
    by (change (Z_to_bv 64 (d + P)) with (wa (d + P)); apply mem_inv_store; [exact MI| exact SOK]).
  assert (MU2 : munch [(d, d + n)] m (write_to_mem m1 (Z_to_bv 64 (d + P)) [b])).
  { change (Z_to_bv 64 (d + P)) with (wa (d + P)). apply munch_write; [exact MU| lia| cbn; lia|]. cbn. lia. }
  assert (WM2 : wmono bsegs m (write_to_mem m1 (Z_to_bv 64 (d + P)) [b]))
    by (change (Z_to_bv 64 (d + P)) with (wa (d + P)); apply wmono_write; exact WM).
  assert (DL2 : length (upd dbs (Z.to_nat P) b) = length src) by (rewrite upd_length; exact DL).
  assert (CP2 : firstn (Z.to_nat (P + 1)) (upd dbs (Z.to_nat P) b) = firstn (Z.to_nat (P + 1)) src).
  { replace (Z.to_nat (P + 1)) with (S (Z.to_nat P)) by lia.
    destruct (upd_app_split dbs (Z.to_nat P) b ltac:(lia)) as (pre & y & post & E & Hlen & Hupd). rewrite Hupd.
    rewrite firstn_app, Hlen, firstn_all2 by lia. replace (S (Z.to_nat P) - Z.to_nat P)%nat with 1%nat by lia. cbn [firstn].
    rewrite (firstn_S_nth src (Z.to_nat P) b Hnth).
    f_equal. rewrite <- CP. rewrite E, firstn_app, Hlen, firstn_all2 by lia. rewrite Nat.sub_diag. cbn. rewrite app_nil_r. reflexivity. }
  remember (write_to_mem m1 (Z_to_bv 64 (d + P)) [b]) as m2 eqn:Em2. clear Em2.
  clear DST SR MI MU WM CP SOK HR SB.
  step. step. step.
  destruct (Z.eq_dec (P + 1) n) as [EN|NE].
  - (* the last byte: out of the loop, return *)
    replace (d + P + 1) with (d + n) by lia. rewrite bv_eqb_refl. cbn [negb]. cbv iota.
    step. step.
    assert (DE : upd dbs (Z.to_nat P) b = src).
    { rewrite <- (firstn_all (upd dbs (Z.to_nat P) b)), <- (firstn_all src), DL2.
      replace (length src) with (Z.to_nat (P + 1)) by lia. exact CP2. }
    rewrite DE in DST2. destruct DST2 as [DB _].
    apply evt_done. unfold imm_post. do 5 eexists. split; [reflexivity|].
    split; [exact MU2|]. split; [exact WM2|]. split; [exact MI2| exact DB].
  - (* back to the loop head with P + 1 *)
    if_true.
    replace (s + P + 1) with (s + (P + 1)) by lia. replace (d + P + 1) with (d + (P + 1)) by lia.
    apply (IH (Z.to_nat (n - (P + 1))) ltac:(lia) (P + 1) m2 (upd dbs (Z.to_nat P) b) (zxb b));
      [reflexivity| lia| exact DST2| exact DL2| exact CP2| | exact MI2| exact MU2| exact WM2].
    replace (Z.to_nat (P + 1)) with (S (Z.to_nat P)) by lia.
    replace (s + (P + 1)) with (s + P + 1) by lia.
    replace (skipn (S (Z.to_nat P)) src) with rest; [exact SR2|].
    rewrite <- (firstn_skipn (Z.to_nat P) src). rewrite ES. rewrite skipn_app, length_firstn.
    replace (S (Z.to_nat P) - Init.Nat.min (Z.to_nat P) (length src))%nat with 1%nat by lia.
    rewrite skipn_all2 by (rewrite length_firstn; lia). reflexivity.
Qed.

End Fwd.

Theorem imemmove_spec : forall (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (src junk : list byte) (d s : Z),
  0 <= d <= s -> s + Z.of_nat (length src) <= 2^47 ->
  rw_cells bsegs m d [CB (length src) junk] -> bytes_at bsegs m s src -> mem_inv bsegs m ->
  evt bsegs (imm_post ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc d src m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 d) (Z_to_bv 64 s) (Z_to_bv 64 (Z.of_nat (length src))) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x69a50) fc None m (seg_rom bsegs)).
Proof.
  intros until s. intros Hds Hsn DST SRC MI.
  pose proof (munch_refl [(d, d + Z.of_nat (length src))] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EUd : bv_unsigned (Z_to_bv 64 d) = d) by (apply unsigned_lit; lia).
  assert (EUs : bv_unsigned (Z_to_bv 64 s) = s) by (apply unsigned_lit; lia).
  assert (EUn : bv_unsigned (Z_to_bv 64 (Z.of_nat (length src))) = Z.of_nat (length src)) by (apply unsigned_lit; lia).
  assert (ESn : bv_signed (Z_to_bv 64 (Z.of_nat (length src))) = Z.of_nat (length src)).
  { unfold bv_signed. rewrite EUn. apply bv_swrap_small. change (bv_half_modulus 64) with (2^63). lia. }
  destruct (Z.eq_dec d s) as [E|NE].
  - (* d = s: nothing moves *)
    subst s. step. if_true. step. if_true. step.
    apply evt_done. unfold imm_post. do 5 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [exact MI| exact SRC].
  - step. if_false.
    destruct (Z.eq_dec (Z.of_nat (length src)) 0) as [N0|N0].
    + step. if_true. step.
      apply evt_done. unfold imm_post. do 5 eexists. split; [reflexivity|].
      destruct src; [| cbn in N0; lia].
      split; [exact MU|]. split; [exact WM|]. split; [exact MI| apply bytes_at_nil; lia].
    + step. if_false. step. step.
      assert (JL : length junk = length src) by (destruct DST as [[WF _] _]; cbn in WF; tauto).
      assert (SRC0 : bytes_at bsegs m (s + 0) (skipn (Z.to_nat 0) src)) by (rewrite Z.add_0_r; exact SRC).
      pose proof (imm_fwd_loop ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m src d s
                ltac:(lia) ltac:(lia) (Z.to_nat (Z.of_nat (length src) - 0)) 0 m junk a4 eq_refl ltac:(lia)
                (u8arr_of_rw_cells bsegs m d (length src) junk DST) JL eq_refl SRC0
                MI MU WM) as L.
      rewrite !Z.add_0_r in L. exact L.
Qed.
