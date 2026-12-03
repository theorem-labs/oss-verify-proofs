(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDeflateParamsAU DriverAstrDeflateParamsScopeAU
  DriverAstrDeflateParamsSpillAU DeflatePrimeBodyA DeflateParamsBranchesAU DeflateParamsCellsA DriverAstrScopedOperationAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmLocalKitSA DriverRuntimeKitA DriverDispatchA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DeflateBlockModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BlkDef.
Local Open Scope Z_scope. Import ListNotations.

Local Ltac size_of_cells :=
  match goal with |- context [Z.of_nat (cells_size ?cs)] =>
    let n:=eval vm_compute in (Z.of_nat (cells_size cs)) in change (Z.of_nat (cells_size cs)) with n end.
Section Live.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation scope := DriverAstrDeflateParamsScopeAU.frame.
Local Notation ctx := (DeflatePrimeBodyA.ctx09 resv).
Local Notation page := DeflateParamsBranchesAU.output_page.
Local Notation updated F m := (write_to_mem m (wa (ac_s1 F+80)) (le8 (wz page))).

Lemma spill F FB R d s m c sv hw p q : ctx F FB sv -> scope F FB R d s m c sv hw p q ->
  let mx:=updated F m in
  scope F FB R d s mx c sv hw p q /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx /\
  rw_cells psegsAUS mx (ac_s1 F+80) [C8 (wz page)] /\ munch [(ac_s1 F+80,ac_s1 F+88)] m mx /\ wmono psegsAUS m mx.
Proof.
  intros (ok & top & fake & len & _) (fp & inv & (frame & word) & rest & loc & shadows) mx.
  assert (pre:DriverAstrDeflateParamsSpillAU.state F FB R d s m c sv) by exact (conj fp (conj inv frame)).
  destruct (DriverAstrDeflateParamsSpillAU.store F FB R d s m c sv 80 (wz page) (conj ok (conj top (conj fake len))) pre ltac:(lia))
    as ((fp' & inv' & frame') & kept & new & writes & mono). fold mx in inv',frame',kept,new,writes,mono.
  replace (ac_s1 F+80+8) with (ac_s1 F+88) in writes by lia.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.slot_bandsA FB fake) as (fb & fhi & sh & shi & cap & atop).
  pose proof ok as (_ & floor & depth & bound & _). unfold ARM_STACK_A in depth. unfold SAU_DS_FRAME in top. pose proof (@ATOP_lo rc).
  assert (transport:forall a cs, a+Z.of_nat (cells_size cs)<=ac_s1 F+80 \/ ac_s1 F+88<=a ->
    rw_cells psegsAUS m a cs -> rw_cells psegsAUS mx a cs).
  { intros a cs bands cells;eapply rw_cells_transport;[exact cells|exact writes|exact mono|]. cbn [disjoint_from];tauto. }
  split;[|exact (conj kept (conj new (conj writes mono)))].
  split;[exact fp'|]. split;[exact inv'|]. split;[split;[exact frame'|eapply transport;[right;lia|exact word]]|].
  destruct rest as (header & (before & left) & (after & right) & start & stop).
  destruct loc as (gap & first & middle & last). destruct shadows as (one & pad & two).
  split.
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.dfk_rest2A.
    split;[|split;[exists before|split;[exists after|split]]].
    all: eapply transport;[left;size_of_cells;unfold SAU_DS_LOC;lia|eassumption].
  - split;[exists gap;split;[|split]|split;[|split]].
    all: eapply transport;[left;size_of_cells;unfold SAU_DS_LOC;lia|eassumption].
Qed.

Definition loaded := forall F FB R0 d0 m0 sv R d s m c idx hn z ds pv lv st output
    (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word) fr fc,
  ctx F FB sv -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R -> scope F FB R d s m c sv (wz hn) (wz 0) (wz 0) ->
  presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m -> DeflatePrimeBodyA.room09 d0 21 d -> dblk d ->
  DeflatePrimeBodyA.src09 d c idx hn z ds pv (wz hn) -> frm0 fc -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m ->
  0<=lv<256 -> 0<=st<256 -> zt_out_ok (d_t d)=true -> 0<output<2^64 ->
  rw_cells psegsAUS m AddrAUS.d_sc_out [C8 (wz output)] -> rw_cells psegsAUS m (ac_s1 F+80) [C8 (wz page)] ->
  rw_cells psegsAUS m (ac_s1 F+88) [C8 (wz (V_A F))] ->
  implMDA R (DriverAstrDeflateParamsAU.change_params idx hn z ds lv st (d_t d) d) s
    (DriverAstrDeflateParamsAU.returned F FB R0 d0 m0 sv)
    (MS (arm_regsSAU F FB (wz 2) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz output)
           a1 a2 a3 a4 a5 a6 a7 (wz pv) (wz (FB+416)) (wz (FB+432)) (wz lv) (wz SHB) (wz st) t3 t4 t5 t6)
        fr (wz DeflateParamsBranchesAU.load_handle) fc None m (seg_rom psegsAUS)).

Theorem selected (continue:loaded) : DriverAstrDeflateParamsAU.selected resv.
Proof.
  intros F FB R0 d0 m0 sv R d s m c idx hn z ds pv lv st output
    ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc context grow current frame room block src f0 kit level strategy out pos global saved.
  pose proof context as (ok & top & fake & len & reserve). pose proof current as (fp & inv & (real & _) & _).
  destruct (DriverAstrDeflateParamsSpillAU.cell F FB R d s m c sv 80 (conj ok (conj top (conj fake len)))
    (conj fp (conj inv real)) ltac:(lia)) as (low & aligned & mi & writable & slot_rng & _).
  destruct (spill F FB R d s m c sv (wz hn) (wz 0) (wz 0) context current) as (next & kept & page_cell & mu & mono).
  set (mx:=updated F m) in *. pose proof (proj1 (proj2 next)) as inv'.
  pose proof (B.minvc_glob13 LR HP AI _ _ _ _ _ _ inv') as globals.
  assert (out_cell:rw_cells psegsAUS mx AddrAUS.d_sc_out [C8 (wz output)]).
  { eapply rw_cells_transport;[exact global|exact mu|exact mono|]. cbn [disjoint_from cells_size csize]. split;[left|exact I].
    pose proof ok as (_ & floor & depth & _);pose proof (@ATOP_lo rc);unfold ARM_STACK_A in depth; unfold SAU_DS_FRAME in top.
    change AddrAUS.d_sc_out with 6454848. unfold ATOP_MIN in *;lia. }
  assert (outer:presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 mx) by (eapply B.presFA_trans13;eassumption).
  apply B.implMDA_prefix13. unfold arm_regsSAU.
  eapply DeflateParamsBranchesAU.output_load;[exact low|exact aligned|exact mi|exact writable|exact slot_rng| |exact out_cell| |].
  - exact (B.minvc_meminv13 LR HP AI _ _ _ _ _ _ inv').
  - destruct fp as (_ & _ & image & _). eapply ExecF.rng_sub';[exact image|vm_compute;intuition congruence].
  - eapply DeflateParamsBranchesAU.output_branch;[lia|lia|]. intro nonzero. apply ExecF.evtF_done.
    eapply (continue F FB R0 d0 m0 sv R d s mx c idx hn z ds pv lv st output);
      first [eassumption|idtac].
    + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverDispatchA.exit_kit_keep;[exact kit|exact kept|exact globals].
    + eapply rw_cells_transport;[exact saved|exact mu|exact mono|]. cbn [disjoint_from cells_size csize];auto with zarith.
Qed.
Theorem operation (continue:loaded) : DriverAstrScopedOperationAU.at_dispatch resv DeflateBlockModel.blocks 4%N.
Proof. exact (DriverAstrDeflateParamsAU.operation resv (selected continue)). Qed.
End Live.
