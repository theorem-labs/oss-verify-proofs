(* SymTab.v (shared walk): a read-only byte table that a shared walk indexes.
   RZSize2Log's count of trailing zeros reads a 64-byte de Bruijn table at the address its code computes with auipc
   ([d_60] of its items, a free parameter); a walk of one build reads the byte from the concrete image by computation.
   The shared walk takes the table's image fact [ro_bytes_b segs d bs = true] (the link proves it by vm_compute, the
   same bytes in both builds) and a range fact for [d]; before a step that fails, [sym_rob] puts in the context the
   cells [ro_cells segs m d [C1 b0; C1 b1; ..]] for the goal's memory, one byte cell each, so that the library's load
   solver reads a literal byte, and [rng R d n].  [unf] unfolds the table's name in the cells (cbv delta [map <name>]):
   one CB cell of the bytes leaves the read byte as [firstn 1 (skipn k <name>)], and the walk's branches on it do not
   compute. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Cells Image.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
Import ListNotations.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Lemma cells_bytes_map_C1 : forall bs, cells_bytes (map C1 bs) = bs.
Proof. induction bs as [|b bs IH]; cbn; [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma cells_wf_map_C1 : forall bs, cells_wf (map C1 bs).
Proof. induction bs as [|b bs IH]; cbn; [exact I | split; [exact I | exact IH]]. Qed.

Lemma sym_rob_image : forall segs m A bs, mem_inv segs m -> ro_bytes_b segs A bs = true -> 0 <= A ->
  A + Z.of_nat (length bs) <= 2^64 -> ro_cells segs m A (map C1 bs).
Proof.
  intros segs m A bs MI B L H. pose proof (ro_cells_image segs m A bs MI B L H) as C.
  unfold ro_cells, cells_at in *. destruct C as [_ BA]. cbn [cells_bytes cbytes] in BA. rewrite app_nil_r in BA.
  split; [apply cells_wf_map_C1 | rewrite cells_bytes_map_C1; exact BA].
Qed.

(** A walk with per-build names adds a literal to a name's value ([add a0, a0, tp] with a0 = 0x10 and tp the
    thread pointer ATP): the stepper writes [Z_to_bv 64 (16 + ATP)], and the load solver, which splits an address as
    [base + literal], does not match it to the cell at [ATP + 0x10].  [zswap] puts the literal last; the steps try
    it when a step fails. *)
Ltac zswap :=
  progress repeat match goal with
  | |- context [Z_to_bv 64 (?c + ?x)] =>
      lazymatch c with Zpos _ => idtac | Zneg _ => idtac end;
      lazymatch x with Zpos _ => fail | Zneg _ => fail | Z0 => fail | _ => idtac end;
      rewrite (Z.add_comm c x)
  end.

Ltac sym_rob d n bs RO unf :=
  lazymatch goal with |- evtF ?segs ?R _ (MS _ _ _ _ _ ?m _) =>
    lazymatch goal with
    | _ : ro_cells segs m d _ |- _ => idtac
    | MI : mem_inv segs m |- _ =>
        let H := fresh "ZROT" in
        assert (H : ro_cells segs m d (map C1 bs))
          by (refine (sym_rob_image segs m d bs MI RO _ _); [lia | change (length bs) with n; lia]);
        unf H
    | _ => idtac
    end;
    lazymatch goal with
    | _ : rng R d (Z.of_nat n) |- _ => idtac
    | _ => let H := fresh "ZRNG" in
           try (assert (H : rng R d (Z.of_nat n)) by
                  (match goal with HR : rng R _ _ |- _ => eapply rng_sub'; [exact HR | lia] end))
    end
  end.
