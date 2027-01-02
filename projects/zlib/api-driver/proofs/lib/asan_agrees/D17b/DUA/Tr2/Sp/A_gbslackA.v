(*           (               )                              (                       ;              row A_gbslackA, row
   waiting A_A04), the r2 ASan library text D17b/DUA/Tr2/Sp/A_gbslackA.v (module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_gbslackA). Text =         D17b/DUA/Sp/A_gbslackA.v (0 replay
   lines) with ONE change: the vocabulary import repathed to r2 (D17b/DUA DAImg stays; ShadowA, StackA, LayoutA move to
   D17b/DUA/Tr2, the r2 path map). The definition names no image address (psegs is DAImg's). The 11-15 header follows. *)
(*        (                ),            (G2, the ASan ORIGINAL image;             's        of        on my stop row):
   Orig/DUA/Sp/A_gbslackA.v, A NEW SMALL TEXT, OWNER         THE DEFINITION [gb_slackA] ALONE.
   SOURCE:        's patched                       (md5                                 ), l.48 to 60, VERBATIM (the
   comment and the definition), with the paths moved (psegs is Orig.DUA.DAImg's). That text is the statement text of
   dsl.c's two deflateParams guards (dslp_deflate_bad, dslp_params_flush): the ORIGINAL program has no such guards, so
   the text has no Orig twin, and the definition lost its home.
   THERE IS NO GUARD IN THIS DEFINITION: it says where the bytes lie that musl's strlen reads past a gz header
   string's buffer (up to the 8-byte boundary after its NUL): at most 7 bytes, in the footprint with the string, the
   two apart from the stack [lo, sp). It names psegs, bytes_at, DslZlib.cstr_of and rng, nothing else.
   WHO NAMES IT AT THE ORIGINAL: the K_DEF serializer's law (A_serLawDA.hdr_slackA) and A4_gbslA.gbsla_proof (the
   slack from the heap's tail law), which A_serDefA cites. The guards' own statements, their stacks and entry
   addresses (the rest of ZdGuardStmtA) are NOT here. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst FP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** the bytes musl's strlen reads past a header string's buffer, up to the 8-byte boundary after its NUL: U's
    ZdGuardStmtU.gb_slack, at most 7 bytes, in the footprint with the string, the two apart from the stack [lo, sp) *)
Definition gb_slackA (RNG : footprint) (m : mem) (HA : Z -> option Z) (key : Z) (o : option (list Z)) (lo sp : Z)
    : Prop :=
  match o with
  | None => True
  | Some l => exists p (sl : list byte), HA key = Some p /\ bytes_at psegs m (p + Z.of_nat (length l)) sl
      /\ (- (p + Z.of_nat (length (DslZlib.cstr_of l)) + 1)) mod 8
           <= Z.of_nat (length l) - Z.of_nat (length (DslZlib.cstr_of l)) - 1 + Z.of_nat (length sl)
      /\ Z.of_nat (length sl) < 8
      /\ rng RNG p (Z.of_nat (length l) + Z.of_nat (length sl))
      /\ (p + Z.of_nat (length l) + Z.of_nat (length sl) <= lo \/ sp <= p)
  end.
