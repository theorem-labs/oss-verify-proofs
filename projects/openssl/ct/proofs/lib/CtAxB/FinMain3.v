(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* [comment removed for export] *)
From OSSVerify.Proofs.openssl.ct.lib.CtLib Require Import ImageCtA.
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith Bool List.
From Stdlib Require Import Uint63.
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From LinuxProcessSemantics.Riscv Require Import Instr.
From OSSVerify.Proofs.openssl.ct.lib Require Import Common.FastWord.
From OSSVerify.Proofs.openssl.ct.lib Require Import Common.Ax.ExTrie VCommon.Ax.AxLazy VCommon.Ax.AxLin VCommon.Ax.AxVal VCommon.Ax.AxBytes VCommon.Ax.AxMem VCommon.Ax.AxState VCommon.Ax.AxSys.
From OSSVerify.Proofs.openssl.ct.lib.AxA Require Import AxExportQ.
From OSSVerify.Proofs.openssl.ct.lib.CtAxB Require Import AxExportS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section Forms.
Variable segs : list Segment.

(* [comment removed for export] *)
Definition ld_form (B : AST) (f : lin) : option lin :=
  match a_load segs (a_mem B) (XS (snd f) (wofZ (fst f))) 8 with
  | Some l => match val_of_bytes (a_facts B) SZ8 false l with
              | XL w => Some (wZ w, [])
              | XS ts o => Some (wZ o, ts)
              | _ => None
              end
  | None => None
  end.

Definition ld_lit (B : AST) (a : Z) : option Z :=
  match ld_form B (a, []) with Some (c, []) => Some c | _ => None end.

(* [comment removed for export] *)
Record pcells : Type := PCells {
  pc_PRB : Z; pc_SB : Z; pc_PAB : Z; pc_TCX : Z; pc_T_off : Z; pc_top_off : Z; pc_FSB : Z; pc_DTV : Z; pc_DNB : Z; pc_SSB : Z; pc_f0 : Z
}.

Definition entry_form (B : AST) : option lin :=
  match List.filter is_entry (a_mem B) with R :: _ => Some (wZ (rg_bo R), rg_ts R) | [] => None end.

Definition bf_of (P : pcells) (B : AST) : option bforms :=
  match entry_form B, ld_form B (pc_PRB P, []), ld_form B (pc_SB P, []), ld_form B (pc_PAB P, []), ld_form B (pc_TCX P, []) with
  | Some fsp, Some fPRB, Some fSB, Some fPAB, Some fTCX =>
      match ld_form B (laddc fTCX (pc_T_off P)) with
      | Some fT =>
          match ld_form B (laddc fT (pc_top_off P)), ld_form B (pc_FSB P, []), ld_form B (pc_DTV P, []), ld_form B (pc_DNB P, []),
                ld_form B (pc_SSB P, []), ld_lit B (pc_f0 P), am_tid (a_model B) with
          | Some ftop, Some fFSB, Some fDTV, Some fDNB, Some fSSB, Some f0, Some (XS tts to) =>
              Some (BForms fsp ftop fPRB fSB fPAB fT fTCX fDTV fFSB fDNB fSSB f0 (wZ to, tts))
          | _, _, _, _, _, _, _ => None
          end
      | None => None
      end
  | _, _, _, _, _ => None
  end.

End Forms.

(* [comment removed for export] *)
Definition PCELLS_B : pcells :=
  PCells 6952984 6953016 6953056 12572120 0x98 8 12436016 12436040 12086632 7826776 7826760.
(* [comment removed for export] *)
