(* Machine-generated data computed from the task's compiled program image (decoder-built tables and encoded data blocks); may contain fragments of third-party object code - see NOTICE. No Anthropic licence header applies to this file. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/plugin-hostd/fuzz_command/lib/A/RT_IImgA.v (donor image sha256 c0661b96b5bd), with its module paths changed and its addresses moved to reac-pw/fuzz_segconf's ASan build. *)
(* Modified by Theorem Labs, 2026-11: internal commit ids in comments replaced by public commits or removed. *)
(* Modified by Theorem Labs, 2026-11: the comment on the row of donor key 0x22e18 ends on the GOT slot 0xa36d8 that the row gives, where it ended on fuzz_command.asan's 0xa7098, and the comment on the GEOMETRY row of donor key 0x35000 says that 0x601000 ends the last range of segments_reserved (AB1h.tfib_res_eq), where it gave fuzz_command.asan's last PT_LOAD end 0x605e78; the header names fuzz_segconf.asan as the image this file instantiates and fuzz_segconf's plain image as the one IImgP carries to, says that the generator line describes the generation of fuzz_command's table, which was then moved to this image, and that RT_IImgA_ok.v checks the rows its lemmas name, where it named fuzz_command.asan, fuzz_command.plain and our IImgP and said every row is checked; the CODEREF rows of donor keys 0x103b3, 0x10884, 0x10964, 0x10984, 0x1ae04, 0x1ae48, 0x21334 and 0x21920 end on the targets they give (0x20819, 0x23318, 0x233f8, 0x23418, 0x43a74, 0x43a70, 0x558dc, 0x43a10), where they ended on fuzz_command.asan's; the second instance's comment gives __wrap_vfprintf 0x43a58, where it gave 0x45174; the comment on the OPEN rows gives this unit's IImgP intervals and deltas and says a key may also lie inside an interval no rule carries on, where it gave fuzz_command's and said each key is an interval end, not an object, or unmapped; its line references point at the lines they name; and the generator line names fuzz_command's table as it was when this file was copied from it, since that file at main has another generator and no row of donor key 0x102a8, and says that this file's code is that file's but for its module paths, its addresses and the exact and interval rows of donor key 0x1d070 (vsprintf), which it leaves out. *)
(* Modified by Theorem Labs, 2026-12: other line numbers in 1 comment; its first line is now the comment for
   machine-generated data. *)
(* Generated, for the table this file was copied from (plugin-hostd/fuzz_command's lib/A/RT_IImgA.v as it was when this file was copied from it), by the image table generator: omx-clap-core/fuzz_manifest's image table generator pointed at fuzz_command's plain and asan images (sha256 a20873dc / c0661b96) and fuzz_command's lib/CJ/RL/I/IImgP.v; this file's code is that file's but for its module paths, its addresses, moved to fuzz_segconf.asan, and the exact and interval rows of donor key 0x1d070 (vsprintf), which it leaves out; the generator's CODEREF rule also reads `auipc rX; addi rY, rX, imm` with rY <> rX (printf_core+0x5ec forms "(null)" so). *)
(* The RImg instance of the ASan printf core (lib/CJ/RL/GXA) on the pinned fuzz_segconf.asan.
   GXA is general in the format (printf_core_a_stmt quantifies fmt and args) and proved (Qed,
   GXA/G_printf_core.v:1036 printf_core_a_proof, GXA/G_vfprintf_snf_closed.v:115
   vfprintf_snf_a_closed).  This file instantiates its image record on fuzz_segconf.asan.

   HOW EACH ROW WAS DECIDED (never by value, never by a uniform delta):
     SYMBOL   the donor address is carried to fuzz_segconf's plain image by the released IImgP map, and
              the plain address lies in a named symbol that the ASan image also has; the row keeps
              the offset inside the symbol.  The plain and ASan sizes agree on every such row.
              The interval rows below are clipped to the symbol's own extent for the same reason:
              a cross-image row is keyed on SYMBOL + OFFSET, never on the bare address, because
              .text, .rodata and .bss shift by different deltas between two builds.
     CODEREF  the object is named by the SAME instruction - same byte offset inside the same
              function of the chain, same opcode - in both images (auipc/addi, auipc/ld or jal).
     CONTENT  the plain object's bytes occur exactly once in the ASan .rodata.
     GEOMETRY an image bound (the last PT_LOAD end, rounded to a page).
   RT_IImgA_ok.v checks the rows its lemmas name (CodeAtT / RoB / RelCode / RelSym / RelNear by
   vm_compute against the image), so a wrong pairing of those rows cannot compile.

   THE ASAN TRAP THIS FILE ENCODES: in an ASan build musl does not call musl.  The jal inside
   sn_write, __fwritex, printf_core, pad and fmt_fp goes to the link-time wrapper, so the rows
   for memcpy, memset, strnlen, wctomb and strerror name __wrap_* and GXA's CopyCall / SetCall /
   StrnlenCall contracts sit on the object the code really jumps to. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.CJ.RL.Reloc Require Import RStep.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.A Require Import AB1v.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.CJ.RL.I Require Export IInst.
Import ListNotations.
Open Scope Z_scope.

Notation KV a b := (a, b) (only parsing).
Notation KV3 a b c := (a, b, c) (only parsing).

Definition A_exact : list (Z * Z) := [
  KV 0x1029e 0x10b77;   (* CODEREF: auipc+addi at printf_core+0x5a8, printf_core+0x5d0, printf_core+0x630, printf_core+0x674, printf_core+0x6dc, p *)
  KV 0x102a8 0x12f00;   (* CONTENT: FMT_emit "%s\n\0" (lib/CJ/RL/GX/Printf_model.v:466), the only NUL-led copy in .rodata *)
  KV 0x102e5 0x158fa;   (* CONTENT: unique in asan .rodata on 32 bytes *)
  KV 0x1032a 0x19801;   (* CONTENT: unique in asan .rodata on 32 bytes *)
  KV 0x10355 0x1d8ca;   (* CONTENT: unique in asan .rodata on 32 bytes *)
  KV 0x1036a 0x1d8df;   (* CONTENT: unique in asan .rodata on 16 bytes *)
  KV 0x103b3 0x20819;   (* CODEREF: auipc+addi at printf_core+0x5ec in both images -> 0x20819 *)
  KV 0x10884 0x23318;   (* CODEREF: auipc+addi at printf_core+0x534 in both images -> 0x23318 *)
  KV 0x10964 0x233f8;   (* CODEREF: auipc+addi at printf_core+0x6ac in both images -> 0x233f8 *)
  KV 0x10984 0x23418;   (* CODEREF: auipc+addi at pop_arg+0x14 in both images -> 0x23418 *)
  KV 0x109cc 0x23460;   (* SYMBOL: symbol states+0x0 (plain size 464, asan size 464); CODEREF agrees (auipc+addi printf_core+0x468) *)
  KV 0x10b9c 0x23630;   (* SYMBOL: symbol xdigits+0x0 (plain size 16, asan size 16); CODEREF agrees (auipc+addi fmt_fp+0x8dc, printf_core+0x768) *)
  KV 0x134a8 0x84cec;   (* SYMBOL: symbol emit_printf+0x0 (plain size 72, asan size 72) *)
  KV 0x15f04 0x908c8;   (* SYMBOL: symbol __stack_chk_fail_local+0x0 (plain size 8, asan size 8); CODEREF agrees (jal fmt_fp+0x16c4, pad+0xd0, pr *)
  KV 0x15f44 0x908d0;   (* SYMBOL: symbol __errno_location+0x0 (plain size 12, asan size 12); CODEREF agrees (jal printf_core+0x5f4, printf_core+ *)
  KV 0x17d50 0x96870;   (* SYMBOL: symbol __fwritex+0x0 (plain size 312, asan size 312); CODEREF agrees (jal fmt_fp+0x33c, fmt_fp+0x35c, fmt_fp+0 *)
  KV 0x17f40 0x96a60;   (* SYMBOL: symbol __towrite+0x0 (plain size 84, asan size 84); CODEREF agrees (jal __fwritex+0xb8, vfprintf+0xd8) *)
  KV 0x183bc 0x960ec;   (* SYMBOL: symbol __stdio_write+0x0 (plain size 400, asan size 400) *)
  KV 0x18554 0x96c30;   (* SYMBOL: symbol vfprintf+0x0 (plain size 432, asan size 432) *)
  KV 0x18704 0x96de0;   (* SYMBOL: symbol printf_core+0x0 (plain size 3632, asan size 3632); CODEREF agrees (jal vfprintf+0x64, vfprintf+0x104) *)
  KV 0x19534 0x97c10;   (* SYMBOL: symbol pop_arg+0x0 (plain size 308, asan size 308); CODEREF agrees (jal printf_core+0x4d8, printf_core+0xcac,  *)
  KV 0x19668 0x97d44;   (* SYMBOL: symbol pad+0x0 (plain size 212, asan size 212); CODEREF agrees (jal fmt_fp+0x14e0, fmt_fp+0x1624, printf_core+ *)
  KV 0x1973c 0x97e18;   (* SYMBOL: symbol fmt_fp+0x0 (plain size 5832, asan size 5832); CODEREF agrees (jal printf_core+0x570) *)
  KV 0x1ae04 0x43a74;   (* CODEREF: jal at printf_core+0x5fc in both images -> 0x43a74 = __wrap_strerror *)
  KV 0x1ae48 0x43a70;   (* CODEREF: jal at printf_core+0x7c8, printf_core+0x824 in both images -> 0x43a70 = __wrap_wctomb *)
  KV 0x1af98 0x8a198;   (* SYMBOL: symbol __extenddftf2+0x0 (plain size 400, asan size 400); CODEREF agrees (jal fmt_fp+0x1b8, fmt_fp+0x28c, fmt_ *)
  KV 0x1cfb4 0x99d40;   (* SYMBOL: symbol vprintf+0x0 (plain size 28, asan size 28) *)
  KV 0x1d084 0x99d5c;   (* SYMBOL: symbol vsnprintf+0x0 (plain size 204, asan size 204) *)
  KV 0x1d150 0x99e28;   (* SYMBOL: symbol sn_write+0x0 (plain size 220, asan size 220); CODEREF agrees (auipc+addi vsnprintf+0x70) *)
  KV 0x21334 0x558dc;   (* CODEREF: jal at __fwritex+0x100, sn_write+0x58, sn_write+0x88 in both images -> 0x558dc = __wrap_memcpy *)
  KV 0x21738 0x558d8;   (* CODEREF: jal at fmt_fp+0x30c, fmt_fp+0x3c8, fmt_fp+0xa50, fmt_fp+0xbac, fmt_fp+0xc48, fmt_fp+0xce0, fmt_fp+0x1138, fmt_ *)
  KV 0x21920 0x43a10;   (* CODEREF: jal at printf_core+0x614 in both images -> 0x43a10 = __wrap_strnlen *)
  KV 0x22e18 0xa36d8;   (* CODEREF: auipc+ld at fmt_fp+0x60, pad+0x20, printf_core+0x64, vfprintf+0x2c, vsnprintf+0x24 in both images -> 0xa36d8 *)
  KV 0x23f60 0xa7128;   (* SYMBOL: symbol __stdout_FILE+0x0 (plain size 232, asan size 232) *)
  KV 0x34288 0x5ff078;   (* SYMBOL: symbol __stack_chk_guard+0x0 (plain size 8, asan size 8) *)
  KV 0x35000 0x601000;   (* GEOMETRY: last PT_LOAD end rounded to a page: the end of segments_reserved's last range [0xa4000, 0x601000) (AB1h.tfib_res_eq) *)
  KV 0x7f000200 0x99d5c;   (* SYMBOL: symbol vsnprintf+0x0 (plain size 204, asan size 204) *)
  KV 0x7f000300 0x99e28;   (* SYMBOL: symbol sn_write+0x0 (plain size 220, asan size 220); CODEREF agrees (auipc+addi vsnprintf+0x70) *)
  KV 0x7f000400 0x96c30;   (* SYMBOL: symbol vfprintf+0x0 (plain size 432, asan size 432) *)
  KV 0x7f000700 0x962e0;   (* SYMBOL: symbol __lockfile+0x0 (plain size 252, asan size 252); CODEREF agrees (jal vfprintf+0x78) *)
  KV 0x7f000800 0x963dc].   (* SYMBOL: symbol __unlockfile+0x0 (plain size 96, asan size 96); CODEREF agrees (jal vfprintf+0x174) *)

Definition A_iv : list (Z * Z * Z) := [
  KV3 0x109cc 0x10b9c (76436);   (* states *)
  KV3 0x134a8 0x134f0 (464964);   (* emit_printf *)
  KV3 0x15f04 0x15f06 (502212);   (* __stack_chk_fail_local *)
  KV3 0x15f44 0x15f50 (502156);   (* __errno_location *)
  KV3 0x17d50 0x17e88 (518944);   (* __fwritex *)
  KV3 0x17f40 0x17f94 (518944);   (* __towrite *)
  KV3 0x18138 0x18234 (516520);   (* __lockfile *)
  KV3 0x18234 0x18294 (516520);   (* __unlockfile *)
  KV3 0x183bc 0x1854c (515376);   (* __stdio_write *)
  KV3 0x18554 0x18704 (517852);   (* vfprintf *)
  KV3 0x18704 0x19534 (517852);   (* printf_core *)
  KV3 0x19534 0x19668 (517852);   (* pop_arg *)
  KV3 0x19668 0x1973c (517852);   (* pad *)
  KV3 0x1973c 0x1ae04 (517852);   (* fmt_fp *)
  KV3 0x1af98 0x1b128 (455168);   (* __extenddftf2 *)
  KV3 0x1cfb4 0x1cfd0 (511372);   (* vprintf *)
  KV3 0x1d084 0x1d150 (511192);   (* vsnprintf *)
  KV3 0x1d150 0x1d22c (511192);   (* sn_write *)
  KV3 0x34288 0x34290 (6073840)].   (* __stack_chk_guard *)

Definition A_sym (k : Z) : Z := tsym A_exact A_iv k.
Definition A_img : RImg := {| img_segs := tfibsegs; sym := A_sym |}.

(* THE SECOND INSTANCE.  GXA's G_vsnprintf.v uses `sym 0x7f000400` as the call target of musl
   vsnprintf, and G_vfprintf_snf_closed.v uses the same symbol for musl vfprintf's body.  In an
   ASan image these are two objects: musl vsnprintf's jal goes to __wrap_vfprintf 0x43a58 (measured
   at vsnprintf's own call site), and the vfprintf interceptor runs before musl vfprintf's body.
   Both GXA sections are parametric in IMG, so vsnprintf is instantiated at A_img_vsn and the
   vfprintf body at A_img; the two agree on every other row (A_sym_vsn_agree), and the
   interceptor's own walk is what joins vsnprintf's hypothesis to the closed body. *)
Definition A_exact_vsn : list (Z * Z) := (0x7f000400, 0x43a58) :: A_exact.
Definition A_sym_vsn (k : Z) : Z := tsym A_exact_vsn A_iv k.
Definition A_img_vsn : RImg := {| img_segs := tfibsegs; sym := A_sym_vsn |}.
Lemma A_sym_vsn_agree : forall k, k <> 0x7f000400 -> A_sym_vsn k = A_sym k.
Proof. intros k Hk. unfold A_sym_vsn, A_sym, tsym, A_exact_vsn. cbn [zlookup]. destruct (Z.eqb_spec k 0x7f000400); [contradiction | reflexivity]. Qed.

(* The rows left on the identity, and why.  Each key is an IImgP interval END (the intervals are
   half-open), an address IImgP does not carry, or a key inside an interval no rule carries on to
   this image; none is named by any image fact of the closure, which RT_IImgA_ok.v checks. *)
(* OPEN donor 0x102bf (3 uses): interval-end of [0x102ac,0x102bf)+183 *)
(* OPEN donor 0x10316 (3 uses): interval-end of [0x102e5,0x10316)+206 *)
(* OPEN donor 0x1034b (3 uses): interval-end of [0x10326,0x1034b)+607 *)
(* OPEN donor 0x10352 (3 uses): unmapped *)
(* OPEN donor 0x17cec (3 uses): iv[0x17cec,0x17cf0)+4264 *)
(* OPEN donor 0x182c4 (3 uses): interval-end of [0x18294,0x182c4)+3496 *)
(* OPEN donor 0x23e70 (3 uses): unmapped *)
(* OPEN donor 0x346e0 (3 uses): unmapped *)
