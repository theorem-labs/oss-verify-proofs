(*                    (erratum ubsan-compress-erratum-1741) by                 = unit-d                 iface0 on U base W5U/U/Zg_zlib_iface.v md5                                   the output in the caller's frame below the stream (uncompress2's buf at *destLen = 0). NEW file. *)
(* w5u-carry (       ): U/Zg_zlib_iface.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.MallocU.RMalloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec Require Import Prelim Malloc Monad Stdio ZApi ZHarness ZInst ZTarget Target Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import Rnd.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.P.Zg_zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zg_zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface InflateState Inflate HarnessSmall ZApiInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
#[local] Transparent the_zapi.

Notation zi_wantsG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.P.Zg_zlib_iface.zi_wantsG.
Notation i_wantsG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.P.Zg_zlib_iface.i_wantsG.
Notation i_okG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.P.Zg_zlib_iface.i_okG.
Notation i_windowG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.P.Zg_zlib_iface.i_windowG.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Notation za := the_zapi.

Section Api.
Variable R : zreps.

(** inflate(strm, Z_NO_FLUSH) with the output range a prefix of a heap block (uncompress2's 1-byte destination at *destLen = 0, avail_out 0) *)
Definition inflate_stmtG0 : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (S C U cl size : Z) (comprc uc : list Z) (is : IS za) (ain no aout : Z)
         (w : option bptr) (Aw : Z) (sp_ : bptr) (As : Z) (p1 p2 : list byte) (lo B : Z) (errv canary : word),
  lx_env m s (iblocks w Aw sp_ As) LB sp tp B lo errv canary ->
  rw_cells usegs m S (zs_pub (C + i_total_in za is) ain (i_total_in za is) (U + no) aout (i_total_out za is) p1 p2) ->
  zr_i R m S (iblocks w Aw sp_ As) is ->
  (exists b, In b LB /\ blk_addr b = C /\ blk_size b = cl) -> u8arr usegs m C (to_bytes comprc) -> zlength comprc = cl ->
  Forall (fun c => 0 <= c < 256) comprc ->
  (exists b, In b LB /\ blk_addr b = U /\ size <= blk_size b) -> u8arr usegs m U (to_bytes uc) -> zlength uc = size ->
  0 <= i_total_in za is -> 0 <= ain -> i_total_in za is + ain <= cl -> ain < 2^31 ->
  0 <= no -> 0 <= aout -> no + aout <= size -> aout < 2^31 ->
  0 <= i_total_out za is -> i_total_out za is + aout < 2^63 ->
  (U + size <= C \/ C + cl <= U) ->
  strm_in_frame sp S B ->
  lo <= bv_unsigned sp - Z_INFLATE_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz S -> a1 = wz Z_NO_FLUSH ->
  implM usegs (if i_wantsG comprc is ain aout w then lib_malloc lops (z_wsize za) else ret lops None) s
        (inflate_postG R ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S C U comprc uc is ain no aout w Aw sp_ As lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz Z_INFLATE) fc None m (seg_rom usegs)).

(** G380 route (E),            the one destLen = 0 call the harness reaches.  uncompress2 at *destLen = 0 calls
    inflate once from the fresh state ([is = i_init]) on its 1-byte stack buffer ([size = 1], [no = 0], [aout = 1])
    with the whole source available, and the harness's source is compress2 of the empty input, one of [SRCS]
    (ZL2W/RtM2UDefs.rt_empty_streams at the use).  A caller-discharged premise: inflate_stmtG0 implies it. *)
Definition inflate_stmtG0E (SRCS : list (list Z)) : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (S C U cl size : Z) (comprc uc : list Z) (is : IS za) (ain no aout : Z)
         (w : option bptr) (Aw : Z) (sp_ : bptr) (As : Z) (p1 p2 : list byte) (lo B : Z) (errv canary : word),
  lx_env m s (iblocks w Aw sp_ As) LB sp tp B lo errv canary ->
  rw_cells usegs m S (zs_pub (C + i_total_in za is) ain (i_total_in za is) (U + no) aout (i_total_out za is) p1 p2) ->
  zr_i R m S (iblocks w Aw sp_ As) is ->
  (exists b, In b LB /\ blk_addr b = C /\ blk_size b = cl) -> u8arr usegs m C (to_bytes comprc) -> zlength comprc = cl ->
  Forall (fun c => 0 <= c < 256) comprc ->
  bv_unsigned sp <= U -> U + size <= S -> u8arr usegs m U (to_bytes uc) -> zlength uc = size ->
  0 <= i_total_in za is -> 0 <= ain -> i_total_in za is + ain <= cl -> ain < 2^31 ->
  0 <= no -> 0 <= aout -> no + aout <= size -> aout < 2^31 ->
  0 <= i_total_out za is -> i_total_out za is + aout < 2^63 ->
  (U + size <= C \/ C + cl <= U) ->
  strm_in_frame sp S B ->
  lo <= bv_unsigned sp - Z_INFLATE_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz S -> a1 = wz Z_NO_FLUSH ->
  is = i_init za -> size = 1 -> no = 0 -> aout = 1 -> In (ztake ain comprc) SRCS ->
  implM usegs (if i_wantsG comprc is ain aout w then lib_malloc lops (z_wsize za) else ret lops None) s
        (inflate_postG R ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S C U comprc uc is ain no aout w Aw sp_ As lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz Z_INFLATE) fc None m (seg_rom usegs)).

(*                       (w14u r6,               ): inflate_stmtG0E_of removed. At 1.4 inflate_stmtG0 (plain 1.4 form, a heap-block destination) no longer implies route (E)'s inflate_stmtG0E (a stack-buffer destination), and route (E) is not ported (         ); nothing in w14u uses it. *)

Lemma inflate_stmtG0E_nil : inflate_stmtG0E [].
Proof. unfold inflate_stmtG0E. intros. match goal with HI : In _ [] |- _ => destruct HI end. Qed.

(** one unit per stream, joined here *)
Lemma inflate_stmtG0E_cons : forall src SRCS, inflate_stmtG0E [src] -> inflate_stmtG0E SRCS -> inflate_stmtG0E (src :: SRCS).
Proof.
  intros src SRCS H1 H2. unfold inflate_stmtG0E in *. intros.
  lazymatch goal with
  | HI : In _ (_ :: _) |- _ => destruct HI as [EI|EI]; [eapply H1; try eassumption; left; exact EI | eapply H2; eassumption]
  end.
Qed.
End Api.
End WithCeiling0.
