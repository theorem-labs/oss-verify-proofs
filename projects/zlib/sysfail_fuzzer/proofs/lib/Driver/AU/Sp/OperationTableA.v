(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Mem Cells Step RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ShadowA op_name_siteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ExitAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobRelroA.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation table := op_name_siteSAU.A_OPN_TABLE.

Definition byte_present (i : nat) : bool :=
  match wview psegsAUS (fun _ => None) (wa (table + Z.of_nat i)) with
  | Some _ => true | None => false end.

Lemma table_bytes : forallb byte_present (seq 0 392) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma from_heap {rc : runConstT} (AI : AMalloc_iface.AMallocIface) L RNG st LB m :
  AMalloc_iface.AHEAP AI L RNG st LB m ->
  op_name_siteSAU.opn_table_cells m /\ ShadowA.shz psegsAUS m table op_name_siteSAU.OPN_TABLE_LEN.
Proof.
  intro H. pose proof (AMalloc_iface.AI_relro AI L RNG st LB m H) as relro.
  split.
  - unfold op_name_siteSAU.opn_table_cells. split.
    + eapply ExitAS.ro_cells_relroSAU; [exact relro|..].
      * vm_compute. discriminate.
      * vm_compute. discriminate.
      * cbn. repeat constructor.
      * vm_compute. reflexivity.
    + change (wr_at psegsAUS m table 392).
      split; [unfold op_name_siteSAU.A_OPN_TABLE; lia|].
      split; [unfold op_name_siteSAU.A_OPN_TABLE; lia|]. intros i I.
      pose proof (proj1 (forallb_forall _ _) table_bytes (Z.to_nat i)
                    (proj2 (in_seq 392 0 (Z.to_nat i)) ltac:(lia))) as present.
      unfold byte_present in present. rewrite Z2Nat.id in present by lia.
      unfold wview in present |- *. rewrite (relro (table + i)) by
        (unfold ABase.ARELRO_LO, ABase.ARELRO_HI, op_name_siteSAU.A_OPN_TABLE; lia).
      destruct (find_segment _ _ _); try discriminate.
      destruct (seg_writable _); try discriminate. destruct (segment_byte_at _ _); discriminate.
  - apply ShadowA.shz0_shz; [unfold op_name_siteSAU.A_OPN_TABLE; lia|unfold op_name_siteSAU.OPN_TABLE_LEN; lia|].
    pose proof (AMalloc_iface.AI_rtcells AI L RNG st LB m H) as AC.
    GlobRelroA.sh_window AC 300%nat 49%nat.
Qed.
