(*         P2-D 2026-10-30: the plain-image (P) twin of J6U/FlGen6u.v (md5 f6baff56), by rename (                  --pname). NEW. *)
(* sizeof_args: 7160 -> 7176 (zl14-85kb) *)
(*           (Part D, B3 stage 2, 2026-10-26): the GENERIC part of example_flush's FlLibStmtU.v, bound to the dsl image.
   These are the z_stream / state-block cells and image facts that J6U/Sync6u states its Section hypotheses with.
   RS = Segs6u.s6u_segs (= DUImg.psegs). The layout constants are AddrU table names. FL_RO_HI = the end of .got: below
   it nothing is ever written (rodata, text, init / fini arrays, data.rel.ro, got of a static RELRO binary), and the
   J6U inflate walks' rod6 range (InflRod6.ROD6_HI, efl's 0x2c2b0 inside .got) lies inside it. (r2: was seg2_lo,
   which did not cover ROD6 and broke ICall6.)
   Left out: example_flush's library contracts (fl_lib) and its driver constants (FL_DATALEN, FL_A_DI / DEFLATE / II /
   INFLATE / ZW / ZB, FL_IFR, FL_ZWD, dptrs). FlLibStmtU itself is unchanged (            , 22:47Z: approved). *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP Require AddrP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import PropExec CatExec CatSim StoreOk Frame Hoare.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Export ZlibStmtBase ExSmallIface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog ZIface DeflateState Deflate InflateState Inflate InflateRc InflateSync
     HarnessKit HarnessFacts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP Require DPImg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.D6P Require Import Segs6p.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

Definition FL_ZCALLOC   : Z := AddrP.f_zcalloc.
Definition FL_ZCFREE    : Z := AddrP.f_zcfree.
Definition FL_RO_LO     : Z := AddrP.img_lo.
Definition FL_RO_HI     : Z := AddrP.sec_got_hi.
Definition FL_IMG_TOP   : Z := AddrP.img_hi.
Definition FL_FRA       : Z := 1024.
Definition FL_ISTATE_N  : Z := 7176.      Definition FL_WIN_N  : Z := 32768.

Definition FL_KEEP : list reg := [3; 4; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv.
Definition rkeep (regs regs' : bvmap 5 word) (l : list reg) : Prop := forall r, In r l -> getr regs' r = getr regs r.
Definition ra_ok (ra : Z) : Prop := 0 <= ra < 2 ^ 64 /\ ra mod 2 = 0.

Record iptrs : Type := IP { ip_strm : Z; ip_p : Z; ip_w : Z }.
(* E9 (      ): the window block is zalloc(1 << wbits), [wn] bytes (was FL_WIN_N, the wbits-15 size) *)
Definition iblocks (q : iptrs) (wn : Z) : list (Z * Z) :=
  (ip_p q, FL_ISTATE_N) :: (if ip_w q =? 0 then [] else [(ip_w q, wn)]).

Section WithSegs.
Let RS := DPImg.psegs.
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
