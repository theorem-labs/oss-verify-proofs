(*                     (                      ;             , for A_A00): r2 ASan twin of the 11-15                      ,
   module OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_strlenA. Text =            relabel/e7 edition (replay count 0),
   no hand edit: the two definitions (strlen_okA, strlen_keptA) are image-free, stated over the r2 D6A names (Segs6a, Callee6a,
   CalleeI6a, RtCellsA, CalleeF6a, StackA) and AddrA's image bounds. *)
(*        (                ),            (G2, the ASan ORIGINAL image): Orig/DUA/Sp/A_strlenA.v: THE strlen
   INTERCEPTOR's PREMISES AND WHAT IT HANDS BACK, AS TWO DEFINITIONS IN ONE SMALL TEXT: `strlen_okA` and
   `strlen_keptA`. In the patched tree they sit inside arm 0's walk text DUA/Sp/A_tr_IA.v (       ; Section I23A),
   which has no Orig twin (it walks the patched dsl_step), and dsl_serialize's string piece (A_serStrA) cites
   `A_tr_IA.strlen_okA`; arm 0's top on the original needs the same two. Both are image-free: they are stated over
   the callee contracts' names (D6A) only.
   THE TWO DEFINITIONS ARE A BYTE COPY of the patched                  l.725-755 (its Section line, its Context and
   the two definitions; the source's path, lines and md5 stand in the comment line before the piece), made by
                             from the spec beside this text. ONE KIND OF CHANGE, the mover's own path rule, said in
   that comment line: a fully qualified name of the patched folders D6A and DUA reads Orig.D6A / Orig.DUA here.
   NOTHING IS RESTATED: a citer writes `A_strlenA.strlen_okA` where the patched text wrote `A_tr_IA.strlen_okA`. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a Callee6a CalleeI6a RtCellsA CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(* ---- VERBATIM BUT 16 PATH MOVES from DUA/Sp/A_tr_IA.v l.725-755 (            ) ---- *)
Section I23A.
  Context {rc : runConstT}.

  (** the interceptor's premises for a string s with its slack, at sp (CalleeF6a.strlen_run6aF's) *)
  Definition strlen_okA (RNG : footprint) (m : mem) (sp s : Z) (str slack : list byte) : Prop :=
    rdn OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs m (Z_to_bv 64 s) (length str + S (length slack))
      = Some (str ++ Z_to_bv 8 0 :: slack)
    /\ ~ In (Z_to_bv 8 0) str
    /\ (- (s + Z.of_nat (length str) + 1)) mod 8 <= Z.of_nat (length slack)
    /\ 0 <= s /\ s + Z.of_nat (length str) + 1 + Z.of_nat (length slack) < 2 ^ 64
    /\ shz OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs m s (Z.of_nat (length str) + 1)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win m s (Z.of_nat (length str) + 1)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeI6a.rt_real_slots m
    /\ mem_inv psegs m
    /\ HIGHMEM_LO <= sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK /\ sp <= 2 ^ 47
    /\ stk_shz0 psegs m sp OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m (sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK)
         OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK
    /\ (s + Z.of_nat (length str) + 1 + Z.of_nat (length slack) <= sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK
        \/ sp <= s)
    /\ rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)
    /\ rng RNG (sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK) OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK
    /\ rng RNG s (Z.of_nat (length str) + 1 + Z.of_nat (length slack))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng RNG s (Z.of_nat (length str) + 1).

  (** what the interceptor hands back *)
  Definition strlen_keptA (m m' : mem) (sp : Z) : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.agree_out
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.StackA.stk_out sp OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK) m m'
    /\ stk_shz0 psegs m' sp OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK
    /\ (forall x, m x <> None -> m' x <> None) /\ mem_inv psegs m'.
End I23A.
