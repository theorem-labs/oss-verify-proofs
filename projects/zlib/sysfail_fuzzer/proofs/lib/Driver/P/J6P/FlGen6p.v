(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate FlGen6p to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/FlLibStmt.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim StoreOk Frame Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Export ZlibStmtBase ExSmallIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface DeflateState Deflate InflateState Inflate InflateRc InflateSync
     HarnessKit HarnessFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import Segs6p.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Definition FL_A_ISY     : Z := AddrPS.f_inflateSync.
Definition FL_ZCALLOC   : Z := AddrPS.f_zcalloc.
Definition FL_ZCFREE    : Z := AddrPS.f_zcfree.
Definition FL_RO_LO     : Z := AddrPS.img_lo.
Definition FL_RO_HI     : Z := AddrPS.sec_got_hi.
Definition FL_IMG_TOP   : Z := AddrPS.img_hi.
Definition FL_FRA       : Z := 1024.
Definition FL_ISTATE_N  : Z := 7176.      Definition FL_WIN_N  : Z := 32768.

Definition FL_KEEP : list reg := [3; 4; 9; 18; 19; 20; 21; 22; 23; 24; 25; 8; 27; 26]%bv.
Definition rkeep (regs regs' : bvmap 5 word) (l : list reg) : Prop := forall r, In r l -> getr regs' r = getr regs r.
Definition ra_ok (ra : Z) : Prop := 0 <= ra < 2 ^ 64 /\ ra mod 2 = 0.

Record iptrs : Type := IP { ip_strm : Z; ip_p : Z; ip_w : Z }.
 
Definition iblocks (q : iptrs) (wn : Z) : list (Z * Z) :=
  (ip_p q, FL_ISTATE_N) :: (if ip_w q =? 0 then [] else [(ip_w q, wn)]).

Section WithSegs.
Let RS := DPSImg.psegsS.
Definition blocks_ok (mem : word -> option byte) (zc : Z) (l : list (Z * Z)) : Prop :=
  Forall (fun bn => blk_okz RS mem FL_IMG_TOP zc (fst bn) (snd bn)) l.
Definition img_clear (mem : word -> option byte) : Prop := forall i, FL_RO_LO <= i < FL_RO_HI -> mem (Z_to_bv 64 i) = None.
Definition wz (l : list (Z * Z)) : list (word * Z) := map (fun bn => (Z_to_bv 64 (fst bn), snd bn)) l.

Definition izs_cells (ma : Z -> Z) (mem : word -> option byte) (strm : Z) (next_in avail_in next_out avail_out : Z) (z : zstrm) (state fa ff : Z) : Prop :=
  cell8 RS mem strm next_in /\ cell4 RS mem (strm + 8) avail_in /\ cell8 RS mem (strm + 16) (zs_total_in z) /\
  cell8 RS mem (strm + 24) next_out /\ cell4 RS mem (strm + 32) avail_out /\ cell8 RS mem (strm + 40) (zs_total_out z) /\
  cell8 RS mem (strm + 48) (ma (zs_msg z)) /\
  cell8 RS mem (strm + 56) state /\ cell8 RS mem (strm + 64) fa /\ cell8 RS mem (strm + 72) ff /\ cell8 RS mem (strm + 80) 0 /\
  cell8 RS mem (strm + 96) (zs_adler z).
End WithSegs.
End FXG.
