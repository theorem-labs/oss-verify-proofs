(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS DPSImg GzRoLitP GzOpenS GzReadP GzStrKeptRoP GzCallP.
Import ListNotations.
Open Scope Z_scope.

 
Definition rd_eof_msg_addr : Z := AddrPS.f_gz_read - 85764.

 
Fixpoint rd_rom_run (a : Z) (n : nat) : list byte :=
  match n with
  | O => []
  | S k => match seg_rom DPSImg.psegsS (Mem.wa a) with
           | Some b => b :: rd_rom_run (a + 1) k
           | None => []
           end
  end.

 
Definition rd_eof_msg_slack : list byte :=
  rd_rom_run (rd_eof_msg_addr + 23) (Z.to_nat ((- (rd_eof_msg_addr + 23)) mod 8)).

 
Lemma rd_eof_msg_len : Z.of_nat (length GzReadM.msg_unexpected_eof) = 22.
Proof. vm_compute. reflexivity. Qed.
Lemma rd_eof_msg_len0 : Z.of_nat (length (zbytes (GzReadM.msg_unexpected_eof ++ [0]))) = 23.
Proof. vm_compute. reflexivity. Qed.
Lemma rd_eof_msg_bounds :
  0 < rd_eof_msg_addr /\ rd_eof_msg_addr + 23 + Z.of_nat (length rd_eof_msg_slack) <= 2 ^ 47
  /\ (- (rd_eof_msg_addr + 23)) mod 8 <= Z.of_nat (length rd_eof_msg_slack).
Proof.
  split; [apply Z.ltb_lt | split; [apply Z.leb_le | apply Z.leb_le]]; vm_compute; reflexivity.
Qed.
Lemma rd_eof_msg_chars : Forall (fun c => 0 < c < 256) GzReadM.msg_unexpected_eof.
Proof.
  assert (H : forallb (fun c => (0 <? c) && (c <? 256)) GzReadM.msg_unexpected_eof = true) by (vm_compute; reflexivity).
  apply Forall_forall. intros c Hc. rewrite forallb_forall in H. specialize (H c Hc).
  apply andb_true_iff in H as [H1 H2]. apply Z.ltb_lt in H1, H2. lia.
Qed.
Lemma rd_eof_msg_ro : Mem.ro_bytes DPSImg.psegsS rd_eof_msg_addr (zbytes (GzReadM.msg_unexpected_eof ++ [0])).
Proof. apply GzRoLitP.ro_bytesb_ok. vm_compute. reflexivity. Qed.
Lemma rd_eof_slack_ro : Mem.ro_bytes DPSImg.psegsS (rd_eof_msg_addr + 23) rd_eof_msg_slack.
Proof. apply GzRoLitP.ro_bytesb_ok. vm_compute. reflexivity. Qed.
Lemma rd_eof_all_ro :
  Mem.ro_bytes DPSImg.psegsS rd_eof_msg_addr (zbytes (GzReadM.msg_unexpected_eof ++ [0]) ++ rd_eof_msg_slack).
Proof. apply GzRoLitP.ro_bytesb_ok. vm_compute. reflexivity. Qed.

 
Lemma rd_eof_range_ro : forall x,
  rd_eof_msg_addr <= x < rd_eof_msg_addr + 23 + Z.of_nat (length rd_eof_msg_slack) ->
  Mem.ro_addr DPSImg.psegsS (Z_to_bv 64 x) = true.
Proof.
  intros x Hx. apply (GzRoLitP.ro_bytes_addr DPSImg.psegsS _ rd_eof_msg_addr x rd_eof_all_ro).
  rewrite length_app, Nat2Z.inj_add, rd_eof_msg_len0. lia.
Qed.



Lemma rd_eof_msg_ok : forall (SYS_B : Z) (sched_fp : Z -> Prop) (rclientS : list block -> Z -> Z -> Prop)
    (gz_defrep : (word -> option byte) -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop)
    (gz_infrep : (word -> option byte) -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop)
    (str_out : Z -> Z -> Prop) (m : word -> option byte) (LBs : list block) (sp tp : word) (L : N -> option block)
    (p : Z) (g : gzst),
  Mem.mem_inv DPSImg.psegsS m -> str_out rd_eof_msg_addr 23 ->
  GzReadP.rep DPSImg.psegsS gz_defrep gz_infrep m L p g ->
  (forall b k x, L b = Some k -> blk_addr k <= x < blk_addr k + blk_size k ->
     Mem.ro_addr DPSImg.psegsS (Z_to_bv 64 x) = false) ->
  GzOpenS.cstr DPSImg.psegsS str_out m rd_eof_msg_addr GzReadM.msg_unexpected_eof
  /\ 0 < rd_eof_msg_addr /\ Z.of_nat (length GzReadM.msg_unexpected_eof) <= 40
  /\ exists slack : list byte, GzOpenS.msg_slack DPSImg.psegsS m rd_eof_msg_addr GzReadM.msg_unexpected_eof slack
       /\ GzOpenS.kept_ro DPSImg.psegsS SYS_B sched_fp rclientS LBs sp tp rd_eof_msg_addr
            (Z.of_nat (length GzReadM.msg_unexpected_eof) + 1 + Z.of_nat (length slack))
       /\ (forall x, rd_eof_msg_addr <= x < rd_eof_msg_addr + (Z.of_nat (length GzReadM.msg_unexpected_eof) + 1
                                                                + Z.of_nat (length slack)) ->
             ~ GzOpenS.gz_error_x L p g x)
       /\ rd_eof_msg_addr + Z.of_nat (length GzReadM.msg_unexpected_eof) + 1 + Z.of_nat (length slack) <= 2^47.
Proof.
  intros SYS_B sched_fp rclientS gz_defrep gz_infrep str_out m LBs sp tp L p g MI SO REP HL.
  pose proof rd_eof_msg_len as LS. pose proof rd_eof_msg_bounds as (B0 & B47 & B8).
  pose proof (Nat2Z.is_nonneg (length rd_eof_msg_slack)) as K0.
  destruct (GzRoLitP.ro_lit_ok DPSImg.psegsS SYS_B sched_fp str_out rclientS tp rd_eof_msg_addr
              GzReadM.msg_unexpected_eof ltac:(lia) ltac:(lia) rd_eof_msg_ro rd_eof_msg_chars
              ltac:(rewrite LS; exact SO)) as (CS & _).
  split; [exact (CS m MI)|]. split; [exact B0|]. split; [lia|].
  exists rd_eof_msg_slack. rewrite LS.
  split.
  { unfold GzOpenS.msg_slack.
    replace (rd_eof_msg_addr + 22 + 1) with (rd_eof_msg_addr + 23) by lia.
    split.
    - apply Mem.ro_bytes_at; [exact MI | lia | lia | exact rd_eof_slack_ro].
    - exact B8. }
  split.
  { unfold GzOpenS.kept_ro, GzStrKeptRoP.gz_str_kept_ro. intros x Hx. right. apply rd_eof_range_ro. lia. }
  split; [| lia].
  intros x Hx EX. pose proof (rd_eof_range_ro x ltac:(lia)) as RO.
  destruct REP as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                   & (k & Lk & Ak & Sk) & _).
  unfold GzOpenS.gz_error_x in EX.
  destruct EX as [EX | [EX | (b & _ & (b' & k' & Hin & Hk' & Hr))]].
  - rewrite (HL _ k x Lk ltac:(lia)) in RO. discriminate RO.
  - rewrite (HL _ k x Lk ltac:(lia)) in RO. discriminate RO.
  - rewrite (HL b' k' x Hk' Hr) in RO. discriminate RO.
Qed.
