(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzStrKeptRoP.
Import ListNotations.
Open Scope Z_scope.

Section GzRoLit.
  Context {rc : runConstT}.
   
  Variable psegsS : list Segment.
  Variable SYS_B : Z.
  Variable sched_fp : Z -> Prop.
  Variable str_out : Z -> Z -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.

   
  Lemma ro_bytes_addr : forall (bs : list byte) (a x : Z), Mem.ro_bytes psegsS a bs ->
    a <= x < a + Z.of_nat (length bs) -> Mem.ro_addr psegsS (Z_to_bv 64 x) = true.
  Proof.
    intros bs a x R Hx.
    destruct (nth_error bs (Z.to_nat (x - a))) as [b|] eqn:E.
    - pose proof (Mem.ro_bytes_nth psegsS bs a (Z.to_nat (x - a)) b R E) as (_ & RO).
      rewrite Z2Nat.id in RO by lia. replace (a + (x - a)) with x in RO by lia. exact RO.
    - apply nth_error_None in E. lia.
  Qed.

   
  Lemma rw_not_ro : forall (m : word -> option byte) (A : Z) (cs : list cell) (x : Z), Mem.mem_inv psegsS m ->
    rw_cells psegsS m A cs -> A <= x < A + Z.of_nat (cells_size cs) -> Mem.ro_addr psegsS (Z_to_bv 64 x) = false.
  Proof.
    intros m A cs x Hm (_ & (_ & _ & W)) Hx.
    pose proof (W (x - A) ltac:(lia)) as Wx. replace (A + (x - A)) with x in Wx by lia.
    destruct (m (Mem.wa x)) as [b|] eqn:E.
    - exact (Hm _ _ E).
    - exact (Mem.wview_not_ro psegsS m (Mem.wa x) Wx E).
  Qed.

   
  Fixpoint ro_bytesb (a : Z) (bs : list byte) : bool :=
    match bs with
    | [] => true
    | b :: bs' =>
        match seg_rom psegsS (Mem.wa a) with
        | Some b' => Z.eqb (bv_unsigned b') (bv_unsigned b)
        | None => false
        end && Mem.ro_addr psegsS (Mem.wa a) && ro_bytesb (a + 1) bs'
    end.

  Lemma ro_bytesb_ok : forall (bs : list byte) (a : Z), ro_bytesb a bs = true -> Mem.ro_bytes psegsS a bs.
  Proof.
    induction bs as [|b bs IH]; intros a H; cbn [ro_bytesb Mem.ro_bytes] in *; [exact I |].
    apply andb_prop in H. destruct H as (H & HR). apply andb_prop in H. destruct H as (HB & HA).
    split; [| exact (IH _ HR)].
    unfold Mem.ro_byte. split; [| exact HA].
    destruct (seg_rom psegsS (Mem.wa a)) as [b'|]; [| discriminate HB].
    apply Z.eqb_eq in HB. f_equal. apply bv_eq. exact HB.
  Qed.

  

  Lemma ro_lit_ok : forall (tp : word) (a : Z) (s : list Z),
    0 <= a -> a + Z.of_nat (length s) + 1 <= 2^64 ->
    Mem.ro_bytes psegsS a (zbytes (s ++ [0])) ->
    Forall (fun c => 0 < c < 256) s -> str_out a (Z.of_nat (length s) + 1) ->
    (forall m' : word -> option byte, Mem.mem_inv psegsS m' -> GzCallP.cstr_at psegsS str_out m' a s)
    /\ (forall (LBs : list block) (sp' : word),
          GzStrKeptRoP.gz_str_kept_ro psegsS SYS_B sched_fp rclientS LBs sp' tp a (Z.of_nat (length s) + 1)).
  Proof.
    intros tp a s A0 AE R HS SO.
    assert (LZ : Z.of_nat (length (zbytes (s ++ [0]))) = Z.of_nat (length s) + 1).
    { unfold zbytes. rewrite length_map, length_app. cbn [length]. lia. }
    split.
    - intros m' Hm. unfold GzCallP.cstr_at. split; [| split; [exact HS | exact SO]].
      apply (Mem.ro_bytes_at psegsS m' a _ Hm A0); [rewrite LZ; clear - AE; lia | exact R].
    - intros LBs sp' x Hx. right. apply (ro_bytes_addr _ a x R). rewrite LZ. exact Hx.
  Qed.
End GzRoLit.
