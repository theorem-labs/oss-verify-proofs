(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzStrKeptRoP GzRoLitP GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS DPSImg RoLitP RMalloc_iface RMalloc_ifaceP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Section GzMsgRoKit.
  Context {rc : runConstT}.
  Variable psegs : list Segment.
  Variable SYS_B : Z.
  Variable sched_fp : Z -> Prop.
  Variable str_out : Z -> Z -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable gz_defrep : mem -> (N -> option block) -> Z
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> Prop.

   
  Definition RHEAP_NOT_RO : Prop :=
    forall (st : PState) (LBs : list block) (m : mem) (k : block) (x : Z),
      RHEAP st LBs m -> In k LBs -> blk_addr k <= x < blk_addr k + blk_size k ->
      Mem.ro_addr psegs (Z_to_bv 64 x) = false.

   
  Lemma gz_msg_freed_in_blks : forall (g : gzst) (b : N), gz_msg_freed g = Some b -> In b (gz_blks g).
  Proof.
    intros g b. unfold gz_msg_freed, gz_blks.
    destruct (gz_msg g) as [|b0 s0]; [intros H; discriminate H|].
    match goal with |- context [if ?c then _ else _] => destruct c end; intros H; [discriminate H|].
    injection H as Eb. subst b. rewrite !in_app_iff. right. right. right. left. left. reflexivity.
  Qed.

   
  Lemma gz_error_x_not_ro : RHEAP_NOT_RO ->
    forall (st : PState) (m : mem) (LB LBL : list block) (L : N -> option block) (p : Z) (g : gzst),
      Mem.mem_inv psegs m -> gzrep psegs gz_defrep gz_infrep m L p g -> gz_in_heap L g LBL -> RHEAP st (LB ++ LBL) m ->
      forall x, GzOpenS.gz_error_x L p g x -> Mem.ro_addr psegs (Z_to_bv 64 x) = false.
  Proof.
    intros NR st m LB LBL L p g MI GR GH HR x X.
    unfold GzOpenS.gz_error_x in X.
    destruct X as [X|[X|(b & Hf & (b' & k & Hb' & Lb' & Hx))]].
    1, 2: destruct GR as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                          & _ & RW & _);
          apply (GzRoLitP.rw_not_ro psegs m p _ x MI RW);
          cbn [gz_cells cells_size csize c4 c8]; lia.
    destruct Hb' as [Eb|[]]. subst b'.
    destruct GH as (_ & HIN & _).
    destruct (HIN b (gz_msg_freed_in_blks g b Hf)) as (k' & Lk' & Ik').
    rewrite Lb' in Lk'. injection Lk' as Ek. subst k'.
    exact (NR st (LB ++ LBL) m k x HR (in_or_app LB LBL k (or_intror Ik')) Hx).
  Qed.

   
  Lemma gz_msg_some_ok :
    forall (m : mem) (a : Z) (s : list Z) (slack : list byte) (LBs : list block) (sp tp : word)
           (L : N -> option block) (p : Z) (g : gzst),
      0 < a -> a + Z.of_nat (length s) + 8 <= 2^47 ->
      Mem.bytes_at psegs m a (zbytes (s ++ [0])) -> Forall (fun c => 0 < c < 256) s -> Z.of_nat (length s) <= 40 ->
      (forall x, a <= x < a + Z.of_nat (length s) + 8 -> Mem.ro_addr psegs (Z_to_bv 64 x) = true) ->
      Mem.bytes_at psegs m (a + Z.of_nat (length s) + 1) slack ->
      (- (a + Z.of_nat (length s) + 1)) mod 8 <= Z.of_nat (length slack) <= 7 ->
      str_out a (Z.of_nat (length s) + 1) ->
      (forall x, GzOpenS.gz_error_x L p g x -> Mem.ro_addr psegs (Z_to_bv 64 x) = false) ->
      GzOpenS.cstr psegs str_out m a s /\ 0 < a /\ Z.of_nat (length s) <= 40
      /\ exists slack' : list byte, GzOpenS.msg_slack psegs m a s slack'
           /\ GzOpenS.kept_ro psegs SYS_B sched_fp rclientS LBs sp tp a (Z.of_nat (length s) + 1 + Z.of_nat (length slack'))
           /\ GzOpenS.msg_avoids_x L p g a (Z.of_nat (length s) + 1 + Z.of_nat (length slack'))
           /\ a + Z.of_nat (length s) + 1 + Z.of_nat (length slack') <= 2^47.
  Proof.
    intros m a s slack LBs sp tp L p g A0 AE BY BR LEN RO SL SLB SO XNR.
    split. { unfold GzOpenS.cstr, GzCallP.cstr_at. split; [exact BY| split; [exact BR| exact SO]]. }
    split; [exact A0|]. split; [exact LEN|].
    exists slack. split. { unfold GzOpenS.msg_slack. split; [exact SL| exact (proj1 SLB)]. }
    split. { unfold GzOpenS.kept_ro, GzStrKeptRoP.gz_str_kept_ro. intros x Hx. right. apply RO. lia. }
    split; [| lia].
    unfold GzOpenS.msg_avoids_x. intros x Hx X. apply XNR in X. rewrite (RO x ltac:(lia)) in X. discriminate X.
  Qed.

   
  Definition rom_slack (b : Z) (n : nat) : list byte :=
    map (fun i => match seg_rom psegs (Mem.wa (b + Z.of_nat i)) with Some y => y | None => Z_to_bv 8 0 end) (seq 0 n).

  Lemma rom_slack_length : forall b n, length (rom_slack b n) = n.
  Proof. intros b n. unfold rom_slack. rewrite length_map, length_seq. reflexivity. Qed.

   
  Lemma rom_slack_at : forall (m : mem) b n, Mem.mem_inv psegs m -> 0 <= b -> b + Z.of_nat n <= 2^64 ->
    GzRoLitP.ro_bytesb psegs b (rom_slack b n) = true -> Mem.bytes_at psegs m b (rom_slack b n).
  Proof.
    intros m b n MI B0 BE C. apply (Mem.ro_bytes_at psegs m b); [exact MI| exact B0| rewrite rom_slack_length; exact BE|].
    exact (GzRoLitP.ro_bytesb_ok psegs _ b C).
  Qed.
End GzMsgRoKit.

Section GzMsgRoKitP.
  Context {rc : runConstT}.

   
  Lemma rheap_not_ro_P : RHEAP_NOT_RO DPSImg.psegsS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RHEAP.
  Proof.
    intros st LBs m k x HR Hk Hx.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_block_range_proof st LBs m k HR Hk)
      as (A0 & _ & N0 & AT & IM).
    pose proof (@ATOP_hi rc) as AH.
    rewrite DPSImg.p_ro_addr. rewrite Z_to_bv_small by (unfold bv_modulus; cbn; lia).
    destruct IM as [IM|IM].
    - destruct (Z.leb_spec AddrPS.img_lo x); [lia| reflexivity].
    - destruct (Z.leb_spec AddrPS.img_lo x); cbn [andb]; [| reflexivity].
      destruct (Z.ltb_spec x AddrPS.seg2_lo); [lia| reflexivity].
  Qed.
End GzMsgRoKitP.

 
Lemma gz_ungetc_room_lit_P : forall m : mem, Mem.mem_inv DPSImg.psegsS m ->
  exists slack : list byte,
    let a := AddrPS.a_gzungetc_1 in let s := RoLitP.GzMsg.ungetc_room in
    0 < a /\ a + Z.of_nat (length s) + 8 <= 2^47
    /\ Mem.bytes_at DPSImg.psegsS m a (zbytes (s ++ [0])) /\ Forall (fun c => 0 < c < 256) s /\ Z.of_nat (length s) <= 40
    /\ (forall x, a <= x < a + Z.of_nat (length s) + 8 -> Mem.ro_addr DPSImg.psegsS (Z_to_bv 64 x) = true)
    /\ Mem.bytes_at DPSImg.psegsS m (a + Z.of_nat (length s) + 1) slack
    /\ (- (a + Z.of_nat (length s) + 1)) mod 8 <= Z.of_nat (length slack) <= 7.
Proof.
  intros m MI.
  pose proof (RoLitP.gz_ro_lits_ok AddrPS.a_gzungetc_1 RoLitP.GzMsg.ungetc_room
                ltac:(do 7 right; left; reflexivity)) as (RO & BY & BR).
  set (b := AddrPS.a_gzungetc_1 + Z.of_nat (length RoLitP.GzMsg.ungetc_room) + 1).
  exists (rom_slack DPSImg.psegsS b (Z.to_nat ((- b) mod 8))).
  cbv zeta. fold b.
  assert (LS : Z.of_nat (length RoLitP.GzMsg.ungetc_room) = 30) by reflexivity.
  split; [lia|]. split; [lia|].
  split; [exact (BY m MI)|]. split; [exact BR|]. split; [lia|]. split; [exact RO|].
  split.
  - apply rom_slack_at; [exact MI| unfold b; lia| unfold b; rewrite LS; apply Z.leb_le; vm_compute; reflexivity|].
    unfold b. vm_compute. reflexivity.
  - rewrite rom_slack_length. unfold b. rewrite LS. split; apply Z.leb_le; vm_compute; reflexivity.
Qed.

Lemma gz_ungetc_eof_lit_P : forall m : mem, Mem.mem_inv DPSImg.psegsS m ->
  exists slack : list byte,
    let a := AddrPS.a_gzungetc_2 in let s := RoLitP.GzMsg.eof in
    0 < a /\ a + Z.of_nat (length s) + 8 <= 2^47
    /\ Mem.bytes_at DPSImg.psegsS m a (zbytes (s ++ [0])) /\ Forall (fun c => 0 < c < 256) s /\ Z.of_nat (length s) <= 40
    /\ (forall x, a <= x < a + Z.of_nat (length s) + 8 -> Mem.ro_addr DPSImg.psegsS (Z_to_bv 64 x) = true)
    /\ Mem.bytes_at DPSImg.psegsS m (a + Z.of_nat (length s) + 1) slack
    /\ (- (a + Z.of_nat (length s) + 1)) mod 8 <= Z.of_nat (length slack) <= 7.
Proof.
  intros m MI.
  pose proof (RoLitP.gz_ro_lits_ok AddrPS.a_gzungetc_2 RoLitP.GzMsg.eof
                ltac:(do 4 right; left; reflexivity)) as (RO & BY & BR).
  set (b := AddrPS.a_gzungetc_2 + Z.of_nat (length RoLitP.GzMsg.eof) + 1).
  exists (rom_slack DPSImg.psegsS b (Z.to_nat ((- b) mod 8))).
  cbv zeta. fold b.
  assert (LS : Z.of_nat (length RoLitP.GzMsg.eof) = 22) by reflexivity.
  split; [lia|]. split; [lia|].
  split; [exact (BY m MI)|]. split; [exact BR|]. split; [lia|]. split; [exact RO|].
  split.
  - apply rom_slack_at; [exact MI| unfold b; lia| unfold b; rewrite LS; apply Z.leb_le; vm_compute; reflexivity|].
    unfold b. vm_compute. reflexivity.
  - rewrite rom_slack_length. unfold b. rewrite LS. split; apply Z.leb_le; vm_compute; reflexivity.
Qed.
