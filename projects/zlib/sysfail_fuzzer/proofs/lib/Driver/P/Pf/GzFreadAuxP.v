(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRun GzRdSFuel GzRdOpsM GzReadFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS DPSImg GzRoLitP GzOpenS GzReadP GzStrKeptRoP GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState DslMonad ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
Import ListNotations.
Open Scope Z_scope.

 
Lemma fread_g1_fields : forall g, let g1 := GzStateS.gz_error_m g ZIface.Z_OK None None in
  g1 = gz_set_errmsg ZIface.Z_OK GzNoMsg g
  /\ gz_self g1 = gz_self g /\ gz_mode g1 = gz_mode g /\ gz_have g1 = gz_have g /\ gz_next g1 = gz_next g
  /\ gz_pos g1 = gz_pos g /\ gz_skip g1 = gz_skip g /\ gz_fd g1 = gz_fd g /\ gz_size g1 = gz_size g
  /\ gz_want g1 = gz_want g /\ gz_in g1 = gz_in g /\ gz_out g1 = gz_out g /\ gz_strm g1 = gz_strm g
  /\ gz_how g1 = gz_how g /\ gz_again g1 = gz_again g /\ gz_eof g1 = gz_eof g /\ gz_past g1 = gz_past g
  /\ gz_avail_in g1 = gz_avail_in g /\ gz_next_in g1 = gz_next_in g /\ gz_direct g1 = gz_direct g
  /\ gz_junk g1 = gz_junk g /\ gz_path g1 = gz_path g /\ gz_path_blk g1 = gz_path_blk g
  /\ gz_err g1 = ZIface.Z_OK /\ gz_msg g1 = GzNoMsg.
Proof. intros g g1. unfold g1, gz_error_m. repeat split; reflexivity. Qed.

Lemma fread_g1_ok : forall g, gz_mode g = GZ_READ -> gz_again g <> 0 ->
    GzReadM.gz_rhinv g -> GzReadRun.gz_rdW g ->
    (GzStateS.gz_how g = GzStateS.COPY -> GzStateS.gz_avail_in g = 0) ->
    (GzStateS.gz_how g <> GzStateS.COPY -> GzStateS.gz_eof g <> 0 -> GzStateS.gz_again g = 0 \/ GzStateS.gz_avail_in g = 0) ->
    let g1 := GzStateS.gz_error_m g ZIface.Z_OK None None in
    gz_mode g1 = GZ_READ /\ gz_err g1 = 0 /\ gz_again g1 = gz_again g /\ gz_have g1 = gz_have g /\ gz_fd g1 = gz_fd g
    /\ GzRdSFuel.GZ_RD_SFUEL g1 = GzRdSFuel.GZ_RD_SFUEL g
    /\ GzReadM.gz_rhinv g1 /\ GzReadRun.gz_rdW g1
    /\ (GzStateS.gz_how g1 = GzStateS.COPY -> GzStateS.gz_avail_in g1 = 0)
    /\ (GzStateS.gz_how g1 <> GzStateS.COPY -> GzStateS.gz_eof g1 <> 0 -> GzStateS.gz_again g1 = 0 \/ GzStateS.gz_avail_in g1 = 0).
Proof.
  intros g MD _ RH WD CP ST g1.
  assert (E1 : g1 = gz_set_errmsg ZIface.Z_OK GzNoMsg g) by reflexivity.
  rewrite E1.
  destruct RH as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & C13 & C14 & C15 & C16 & C17 & _ & C19).
  assert (IE : In (gz_err (gz_set_errmsg ZIface.Z_OK GzNoMsg g))
                 [ZIface.Z_OK; ZIface.Z_BUF_ERROR; ZIface.Z_ERRNO; ZIface.Z_STREAM_ERROR; ZIface.Z_DATA_ERROR;
                  ZIface.Z_MEM_ERROR]) by (cbn; left; reflexivity).
  split; [exact MD|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
   
  split; [unfold GzRdSFuel.GZ_RD_SFUEL; f_equal; f_equal; f_equal; reflexivity|].
  split.
  { exact (conj C1 (conj C2 (conj C3 (conj C4 (conj C5 (conj C6 (conj C7 (conj C8 (conj C9 (conj C10 (conj C11
      (conj C12 (conj C13 (conj C14 (conj C15 (conj C16 (conj C17 (conj IE C19)))))))))))))))))). }
  split; [exact WD|]. split; [exact CP | exact ST].
Qed.

 
Lemma fread_err_ok : forall g err msg alloc,
    GzReadM.gz_rhinv g -> GzReadRun.gz_rdW g ->
    (GzStateS.gz_how g = GzStateS.COPY -> GzStateS.gz_avail_in g = 0) ->
    In err [ZIface.Z_OK; ZIface.Z_BUF_ERROR; ZIface.Z_ERRNO; ZIface.Z_STREAM_ERROR; ZIface.Z_DATA_ERROR; ZIface.Z_MEM_ERROR] ->
    let g2 := GzStateS.gz_error_m g err msg alloc in
    GzReadM.gz_rhinv g2 /\ GzReadRun.gz_rdW g2
    /\ (GzStateS.gz_how g2 = GzStateS.COPY -> GzStateS.gz_avail_in g2 = 0).
Proof.
  intros g err msg alloc RH WD CP IE g2.
  split; [exact (GzReadFacts.rhinv_error_m g err msg alloc RH IE)|].
  unfold g2, gz_error_m.
  destruct msg as [s|]; [destruct (err =? ZIface.Z_MEM_ERROR); [|destruct alloc]|]; split; first [exact WD | exact CP].
Qed.

 
Definition fread_msg_addr : Z := AddrPS.f_gzfread + 164 - 20 * 4096 - 2026.
 
Definition fread_msg_slack : list byte :=
  match seg_rom DPSImg.psegsS (Mem.wa (fread_msg_addr + 33)) with Some b => [b] | None => [] end.

 
Lemma fread_msg_len : Z.of_nat (length GzRdOpsM.msg_fread_ovf) = 32.
Proof. vm_compute. reflexivity. Qed.
Lemma fread_slack_len : Z.of_nat (length fread_msg_slack) = 1.
Proof. vm_compute. reflexivity. Qed.
Lemma fread_msg_bounds : 0 < fread_msg_addr /\ fread_msg_addr + 34 <= 2 ^ 47 /\ (- (fread_msg_addr + 33)) mod 8 <= 1.
Proof.
  split; [apply Z.ltb_lt | split; [apply Z.leb_le | apply Z.leb_le]]; vm_compute; reflexivity.
Qed.
Lemma fread_msg_chars : Forall (fun c => 0 < c < 256) GzRdOpsM.msg_fread_ovf.
Proof.
  assert (H : forallb (fun c => (0 <? c) && (c <? 256)) GzRdOpsM.msg_fread_ovf = true) by (vm_compute; reflexivity).
  apply Forall_forall. intros c Hc. rewrite forallb_forall in H. specialize (H c Hc).
  apply andb_true_iff in H as [H1 H2]. apply Z.ltb_lt in H1, H2. lia.
Qed.
Lemma fread_msg_ro : Mem.ro_bytes DPSImg.psegsS fread_msg_addr (zbytes (GzRdOpsM.msg_fread_ovf ++ [0])).
Proof. apply GzRoLitP.ro_bytesb_ok. vm_compute. reflexivity. Qed.
Lemma fread_slack_ro : Mem.ro_bytes DPSImg.psegsS (fread_msg_addr + 33) fread_msg_slack.
Proof. apply GzRoLitP.ro_bytesb_ok. vm_compute. reflexivity. Qed.
Lemma fread_all_ro : Mem.ro_bytes DPSImg.psegsS fread_msg_addr (zbytes (GzRdOpsM.msg_fread_ovf ++ [0]) ++ fread_msg_slack).
Proof. apply GzRoLitP.ro_bytesb_ok. vm_compute. reflexivity. Qed.
 
Lemma fread_range_ro : forall x, fread_msg_addr <= x < fread_msg_addr + 34 ->
  Mem.ro_addr DPSImg.psegsS (Z_to_bv 64 x) = true.
Proof.
  intros x Hx. apply (GzRoLitP.ro_bytes_addr DPSImg.psegsS _ fread_msg_addr x fread_all_ro).
  assert (L : Z.of_nat (length (zbytes (GzRdOpsM.msg_fread_ovf ++ [0]) ++ fread_msg_slack)) = 34)
    by (vm_compute; reflexivity).
  rewrite L. exact Hx.
Qed.



Lemma fread_msg_ok : forall (SYS_B : Z) (sched_fp : Z -> Prop) (rclientS : list block -> Z -> Z -> Prop)
    (gz_defrep : (word -> option byte) -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop)
    (gz_infrep : (word -> option byte) -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop)
    (str_out : Z -> Z -> Prop) (m : word -> option byte) (LBs : list block) (sp tp : word) (L : N -> option block)
    (p : Z) (g : gzst),
  Mem.mem_inv DPSImg.psegsS m -> str_out fread_msg_addr 33 ->
  GzReadP.rep DPSImg.psegsS gz_defrep gz_infrep m L p g ->
  (forall b k x, L b = Some k -> blk_addr k <= x < blk_addr k + blk_size k ->
     Mem.ro_addr DPSImg.psegsS (Z_to_bv 64 x) = false) ->
  GzOpenS.cstr DPSImg.psegsS str_out m fread_msg_addr GzRdOpsM.msg_fread_ovf
  /\ 0 < fread_msg_addr /\ Z.of_nat (length GzRdOpsM.msg_fread_ovf) <= 40
  /\ exists slack : list byte, GzOpenS.msg_slack DPSImg.psegsS m fread_msg_addr GzRdOpsM.msg_fread_ovf slack
       /\ GzOpenS.kept_ro DPSImg.psegsS SYS_B sched_fp rclientS LBs sp tp fread_msg_addr
            (Z.of_nat (length GzRdOpsM.msg_fread_ovf) + 1 + Z.of_nat (length slack))
       /\ (forall x, fread_msg_addr <= x < fread_msg_addr + (Z.of_nat (length GzRdOpsM.msg_fread_ovf) + 1
                                                            + Z.of_nat (length slack)) ->
             ~ GzOpenS.gz_error_x L p g x)
       /\ fread_msg_addr + Z.of_nat (length GzRdOpsM.msg_fread_ovf) + 1 + Z.of_nat (length slack) <= 2^47.
Proof.
  intros SYS_B sched_fp rclientS gz_defrep gz_infrep str_out m LBs sp tp L p g MI SO REP HL.
  pose proof fread_msg_len as LS. pose proof fread_slack_len as LK. pose proof fread_msg_bounds as (B0 & B47 & B8).
  destruct (GzRoLitP.ro_lit_ok DPSImg.psegsS SYS_B sched_fp str_out rclientS tp fread_msg_addr GzRdOpsM.msg_fread_ovf
              ltac:(lia) ltac:(lia) fread_msg_ro fread_msg_chars ltac:(rewrite LS; exact SO)) as (CS & _).
  split; [exact (CS m MI)|]. split; [exact B0|]. split; [lia|].
  exists fread_msg_slack. rewrite LS, LK.
  split.
  { unfold GzOpenS.msg_slack.
    replace (fread_msg_addr + Z.of_nat (length GzRdOpsM.msg_fread_ovf) + 1) with (fread_msg_addr + 33) by lia.
    split.
    - apply Mem.ro_bytes_at; [exact MI | lia | rewrite LK; lia | exact fread_slack_ro].
    - rewrite LK. exact B8. }
  split.
  { unfold GzOpenS.kept_ro, GzStrKeptRoP.gz_str_kept_ro. intros x Hx. right. apply fread_range_ro. lia. }
  split; [| lia].
  intros x Hx EX. pose proof (fread_range_ro x ltac:(lia)) as RO.
  destruct REP as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                   & (k & Lk & Ak & Sk) & _).
  unfold GzOpenS.gz_error_x in EX.
  destruct EX as [EX | [EX | (b & _ & (b' & k' & Hin & Hk' & Hr))]].
  - rewrite (HL _ k x Lk ltac:(lia)) in RO. discriminate RO.
  - rewrite (HL _ k x Lk ltac:(lia)) in RO. discriminate RO.
  - rewrite (HL b' k' x Hk' Hr) in RO. discriminate RO.
Qed.

 
Lemma fr_zliftS_map : forall {A B : Type} (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) (h : A -> B)
    (d : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (st : PState)
    (Q : B * DState.dstate bptr DslZlibS.zt DslZlibS.zobj -> PState -> machine_state -> Prop) (ms : machine_state),
  implM DPSImg.psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m d) st (fun r st' ms' => Q (h (fst r), snd r) st' ms') ms ->
  implM DPSImg.psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => ZIface.sbind (m hk) (fun a => ZIface.sret (h a))) d) st Q ms.
Proof.
  intros A B m h d st Q ms H.
  pose proof (ZliftSKitP.zliftS_gs0 (St := PState) (ptr := bptr) raw_malloc raw_free) as E.
  unfold ZliftSKitP.zliftS_gs0_stmt in E.
  rewrite E in H. rewrite E. cbv beta. unfold ZIface.sbind, ZIface.sret. cbv beta.
  revert H.
  destruct (m (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d)) as [[a g] | bs k | c | k]; cbn [Prog.mbind fst snd]; intros H.
  -  
    eapply (ZcLift.implMD_bind_contP DPSImg.psegsS (fun _ _ => True)); [ | exact H | ].
    + intros s. apply ZcLift.leaves_true.
    + intros u d1 s1 ms1 _ H1. cbv beta in H1 |- *.
      eapply (ZcLift.implMD_bind_contP DPSImg.psegsS (fun _ _ => True)); [ | exact H1 | ].
      * intros s. apply ZcLift.leaves_true.
      * intros v d2 s2 ms2 _ H2. exact H2.
  - apply DslMonad.implMD_unr.
  - apply DslMonad.implMD_unr.
  - apply DslMonad.implMD_unr.
Qed.
