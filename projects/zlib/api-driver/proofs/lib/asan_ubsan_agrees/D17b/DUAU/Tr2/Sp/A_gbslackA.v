(*            (shared C5               , rules                ):                              ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*        (                ),            (the delivered 17b image, Both = ASan + UBSan):
   D17b/Both/DUA/Sp/A_gbslackA.v, A NEW SMALL TEXT, OWNER         THE DEFINITION [gb_slackA] ALONE.
               patched                            (the      tree's text), l.53 to 65, VERBATIM (the comment and the
   definition), with the paths moved (psegs is D17b.Both.DUA.DAImg's). That text is the statement text of dsl.c's two
   deflateParams guards (dslp_deflate_bad, dslp_params_flush): the 17b program has no such functions (the mover
   refused the text: "uses 2 name(s) the unpatched AddrA does not have"), so the definition lost its home, exactly as
   at the no-patch ASan image (Orig/DUA/Sp/A_gbslackA.v r0, the same words).
   THERE IS NO GUARD IN THIS DEFINITION: it says where the bytes lie that musl's strlen reads past a gz header
   string's buffer (up to the 8-byte boundary after its NUL): at most 7 bytes, in the footprint with the string, the
   two apart from the stack [lo, sp). It names psegs, bytes_at, DslZlib.cstr_of and rng, nothing else.
   WHO NAMES IT AT 17b: the K_DEF serializer's law (A_serLawDA.hdr_slackA) and A4_gbslA (the slack from the heap's
   tail law), which the serializer's tops cite. The guards' own statements, their stacks and entry addresses (the
   rest of ZdGuardStmtA) are NOT here. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst FP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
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
