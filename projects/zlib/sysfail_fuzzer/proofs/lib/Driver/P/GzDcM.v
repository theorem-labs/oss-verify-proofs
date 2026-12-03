(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS RoLitP GzCallP GzOpenS GzStrKeptRoP GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_iface RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).

 
Definition rom_b (x : Z) : byte :=
  match seg_rom psegsS (Z_to_bv 64 x) with Some b => b | None => Z_to_bv 8 0 end.
 
Definition slack7 (x : Z) : list byte :=
  [rom_b x; rom_b (x + 1); rom_b (x + 2); rom_b (x + 3); rom_b (x + 4); rom_b (x + 5); rom_b (x + 6)].
 
Definition slack_ok_b (x : Z) : bool :=
  forallb (fun j => match seg_rom psegsS (Z_to_bv 64 (x + j)) with Some _ => true | None => false end)
    [0; 1; 2; 3; 4; 5; 6].

 
Lemma rom_read : forall (m : mem) x, Mem.mem_inv psegsS m -> 0 <= x < 2^64 ->
  Mem.ro_addr psegsS (Z_to_bv 64 x) = true -> seg_rom psegsS (Z_to_bv 64 x) <> None ->
  Mem.mrd psegsS m (Mem.wa x) = Some (rom_b x).
Proof.
  intros m x MI Hx R S. unfold Mem.wa. rewrite (RoLitP.ro_mrd_romP m _ MI R). unfold rom_b.
  destruct (seg_rom psegsS (Z_to_bv 64 x)) as [b|]; [reflexivity| congruence].
Qed.

Lemma slack_ok_at : forall x j, slack_ok_b x = true -> In j [0; 1; 2; 3; 4; 5; 6] ->
  seg_rom psegsS (Z_to_bv 64 (x + j)) <> None.
Proof.
  intros x j H Hj. unfold slack_ok_b in H. rewrite forallb_forall in H. specialize (H j Hj).
  destruct (seg_rom psegsS (Z_to_bv 64 (x + j))); [discriminate| discriminate H].
Qed.

 
Lemma slack7_bytes : forall (m : mem) x, Mem.mem_inv psegsS m -> 0 <= x -> x + 7 <= 2^64 ->
  (forall y, x <= y < x + 7 -> Mem.ro_addr psegsS (Z_to_bv 64 y) = true) -> slack_ok_b x = true ->
  Mem.bytes_at psegsS m x (slack7 x).
Proof.
  intros m x MI H0 H7 RO SB. unfold Mem.bytes_at. split; [lia|]. split; [unfold slack7; cbn [length]; lia|].
  intros i Hi. unfold slack7 in Hi. cbn [length] in Hi.
  assert (E : forall j, In j [0; 1; 2; 3; 4; 5; 6] -> Mem.mrd psegsS m (Mem.wa (x + j)) = Some (rom_b (x + j))).
  { intros j Hj. assert (Rj : 0 <= j <= 6) by (cbn in Hj; lia).
    apply rom_read; [exact MI| lia| apply RO; lia| exact (slack_ok_at x j SB Hj)]. }
  unfold slack7. rewrite (E (Z.of_nat i)) by (cbn; lia).
  do 7 (destruct i as [|i]; [cbn [nth_error]; f_equal; f_equal; lia|]).
  lia.
Qed.

Section Msg.
  Context {rc : runConstT}.

  

  Lemma lit_msg_pre : forall (str_out : Z -> Z -> Prop) (rclientS : list block -> Z -> Z -> Prop)
      (sched_fp : Z -> Prop) (SYS_B : Z) (m : mem) (LBs : list block) (sp tp : word) (L : N -> option block)
      (p : Z) (g : gzst) (a : Z) (s : list Z),
    Mem.mem_inv psegsS m -> RoLitP.ro_lit a s ->
    slack_ok_b (a + Z.of_nat (length s) + 1) = true ->
    0 < a -> Z.of_nat (length s) <= 40 -> a + Z.of_nat (length s) + 8 <= 2^47 ->
    str_out a (Z.of_nat (length s) + 1) ->
    (forall x, a <= x < a + Z.of_nat (length s) + 8 -> ~ GzOpenS.gz_error_x L p g x) ->
    GzCallP.cstr_at psegsS str_out m a s /\ 0 < a /\ Z.of_nat (length s) <= 40
    /\ exists slack : list byte, GzOpenS.msg_slack psegsS m a s slack
         /\ GzStrKeptRoP.gz_str_kept_ro psegsS SYS_B sched_fp rclientS LBs sp tp a
              (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
         /\ GzOpenS.msg_avoids_x L p g a (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
         /\ a + Z.of_nat (length s) + 1 + Z.of_nat (length slack) <= 2^47.
  Proof.
    intros str_out rclientS sched_fp SYS_B m LBs sp tp L p g a s MI (RO & BY & FB) SB Ha Hl Hb HS HX.
    split; [unfold GzCallP.cstr_at; split; [exact (BY m MI)| split; [exact FB| exact HS]]|].
    split; [exact Ha|]. split; [exact Hl|].
    exists (slack7 (a + Z.of_nat (length s) + 1)).
    assert (L7 : Z.of_nat (length (slack7 (a + Z.of_nat (length s) + 1))) = 7) by reflexivity.
    rewrite L7. split; [|split; [|split]].
    - unfold GzOpenS.msg_slack. split.
      + apply slack7_bytes; [exact MI| lia| lia| intros y Hy; apply RO; lia| exact SB].
      + rewrite L7. pose proof (Z.mod_pos_bound (- (a + Z.of_nat (length s) + 1)) 8 ltac:(lia)). lia.
    - intros x Hx. right. apply RO. lia.
    - intros x Hx. apply HX. lia.
    - lia.
  Qed.

  

  Lemma ro_not_error_x : forall (st : PState) (LBH : list block) (m : mem) (L : N -> option block) (p : Z) (g : gzst) x,
    RMalloc_iface.RHEAP st LBH m ->
    (exists k, In k LBH /\ blk_addr k <= p /\ p + 248 <= blk_addr k + blk_size k) ->
    (forall b k, gz_msg_freed g = Some b -> L b = Some k -> In k LBH) ->
    Mem.ro_addr psegsS (Z_to_bv 64 x) = true -> 0 <= x < 2^64 ->
    ~ GzOpenS.gz_error_x L p g x.
  Proof.
    intros st LBH m L p g x RH (k & Hk & K1 & K2) HF RO Hx.
    rewrite p_ro_addr in RO. rewrite unsigned_lit in RO by lia.
    apply andb_true_iff in RO. destruct RO as [R1 R2]. apply Z.leb_le in R1. apply Z.ltb_lt in R2.
    assert (S2 : AddrPS.seg2_lo <= AddrPS.img_hi) by (cbv; discriminate).
    destruct (RMalloc_ifaceP.RHEAP_block_range_proof st LBH m k RH Hk) as (_ & _ & _ & _ & KR).
    intros [H|[H|(b & Eb & (b' & k' & Hb' & Lb' & B1 & B2))]].
    - lia.
    - lia.
    - cbn [In] in Hb'. destruct Hb' as [<-|[]].
      destruct (RMalloc_ifaceP.RHEAP_block_range_proof st LBH m k' RH (HF b k' Eb Lb')) as (_ & _ & _ & _ & KR').
      lia.
  Qed.
End Msg.
