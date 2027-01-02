(*                    names pointed at the Orig/ twins by my                        ; no image number stands in a kept line, so the mover did not run; what is cut is said in the comment after the reloc line *)
(* reloc14 f7bdd770222c01b437635747d01789d0 *)
(*        (                ),            (G2, the ASan ORIGINAL image): Orig/ CUT EDITION r0, A TRIAL, of          's
   DUA/Sp/A_entryA          (ASan line, piece 3, r3             dsl_step's entry on the dsl ASan image: the prologue,
   the class-3 fake frame, the jump table to arm k). The original inlines dsl_step in target_run: it has no such
   entry, and the mover refused the text. Other kit texts still take three things from it that name no code of
   dsl_step (      's note walk A_vnvA: the constant [A_UARGOT] and the cell-hiding tactic pair). KEPT VERBATIM:
   [A_UARGOT] (the .got cell of the use-after-return flag, by its AddrA name), [AE_MAGIC] (the frame header's magic
   number), the code-free lists of the patched frame ([A_ENTRY_SHPAT], [entry_shcells], [entry_savesA]) and the
   tactics [hide_cells_but] / [unhide_cells]. CUT, in three ranges marked where they stood: the dispatch point, the
   frame descriptor's name and the jump targets (all code or data of dsl_step), and the whole Section of the entry
   walk. No kept line is changed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA RTlsA ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA EntryKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.CkP Require BridgeKit RegsFull.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a FrameA FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Notation wz z := (Z_to_bv 64 z).

Definition A_UARGOT : Z := AddrA.a___asan_stack_malloc_0_2.
(* Orig/ cut edition: ONE DEFINITION STOOD HERE (the patched text's line 39): the dispatch point of dsl_step *)
Definition AE_MAGIC : Z := 1102416563.                               (** the frame header's [a1115] *)
(* Orig/ cut edition: TWO DEFINITIONS STOOD HERE (the patched text's lines 41 to 56): the name of dsl_step's frame
   descriptor string, and the 28 jump targets inside dsl_step *)

(** the redzone bytes the prologue stores over the frame's 480 bytes, by shadow offset (f1 left, f2 between the
    locals, f8 partial, f3 right), as sb leaves them *)
Definition A_ENTRY_SHPAT : list Z :=
  [-15; -15; -15; -15; -8; -14; -14; -14; -8; -14; -14; -14; -8; -14; -14; -14;
   -8; -14; -8; -14; -8; -14; -8; -14; -8; -14; -8; -14; -8; -14; -8; -14;
   -8; -8; -8; -8; -8; -8; -8; -8; -8; -8; -8; -8; -8; -8; -14; -14; -14; -14; -8; -8; -8; -8; -8; -8; -13; -13; -13; -13].
Definition entry_shcells : list cell := map (fun v => C1 (Z_to_bv 8 v)) A_ENTRY_SHPAT.

(** the 13 registers the prologue saves at +120 .. +216 of the real frame *)
Definition entry_savesA (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : list cell :=
  [C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

(* hide every cell fact but [H0] from the walk kit (it tries to carry each visible one across each store) *)
Ltac hide_cells_but H0 :=
  repeat match goal with
  | H : rw_cells _ _ _ _ |- _ => tryif constr_eq H H0 then fail else (let T := type of H in change (id T) in H)
  end.
(* carry the hidden cell facts across the stores the munch fact [MU] tracks, back into the kit's view *)
Ltac unhide_cells MU :=
  repeat match goal with
  | H : id (rw_cells _ _ _ _) |- _ =>
      unfold id in H; eapply rw_cells_munch in H;
      [| exact MU
       | intros x Hx; cbn in Hx; try (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize in Hx; cbn in Hx);
         cbn [outside]; split; [lia| exact I]]
  end.

(* Orig/ cut edition: THE SECTION OF THE ENTRY WALK STOOD HERE (the patched text's lines 85 to 494): the entry's
   continuation predicates, the dispatch lemma and the walk of dsl_step's prologue. The original has no such code *)
