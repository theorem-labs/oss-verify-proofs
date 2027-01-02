(*          conv_large_r1: TACTIC text from main example_large_fuzzer lib/ubsan_halts_any_exit/U/Zlib_iface.v (md5                                 ), relocated to the round trip UBSan image; head (module paths) from the replayed text it replaces. *)
(* w5u-carry (       ): U/Zlib_iface.v, source md5                                  *)
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
(* reloc-w5rtu 84918170f7a979b7ec464c6ebd337a19 *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* [comment removed for export] *)

(* Modified by Theorem Labs, 2026-12. Use the common stream state and cursor contracts. *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Stream Require Private Buffers Segment.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.MallocU.RMallocRep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.MallocU.RMallocTree.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.MallocU.RMalloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec Require Import Prelim STree Malloc Monad Stdio ZApi ZHarness ZInst ZTarget Target Prog.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Exit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Printf_wfile.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(* w5u-carry: usegs is the header's Local Notation (the round trip's UBSan image) *)
Notation mem := (word -> option byte).
Notation wz := MallocRep.wz.

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import Rnd.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof alloc_ceiling_range as CEIL_RANGE__); std_lia__].
Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.

Definition lops : target_ops (M PState) bptr := Target.ops raw_malloc raw_free ps_so set_so_ps.
Notation za := the_zapi.


Definition LX_FUZZ : Z := (symaddr Symbols.Ubsan.s_LLVMFuzzerTestOneInput).
Definition ZH_TEST_DEFLATE : Z := (symaddr (Symbols.Ubsan.s_target_run + 0x144)%Z).
Definition ZH_TEST_INFLATE : Z := (symaddr (Symbols.Ubsan.s_target_run + 0x94)%Z).
Definition Z_COMPRESSBOUND : Z := (symaddr (Symbols.Ubsan.s_inflate_fast + 0x440)%Z).
Definition Z_DEFLATEINIT_ : Z := (symaddr Symbols.Ubsan.s_deflateInit_).
Definition Z_DEFLATE : Z := (symaddr Symbols.Ubsan.s_deflate).
Definition Z_DEFLATEEND : Z := (symaddr Symbols.Ubsan.s_deflateEnd).
Definition Z_INFLATEINIT_ : Z := (symaddr Symbols.Ubsan.s_inflateInit_).
Definition Z_INFLATE : Z := (symaddr Symbols.Ubsan.s_inflate).
Definition Z_INFLATEEND : Z := (symaddr Symbols.Ubsan.s_inflateEnd).
Definition R_CALLOC : Z := (symaddr Symbols.Ubsan.s_abort).
Definition R_BCMP : Z := (symaddr (Symbols.Ubsan.s___divtf3 + 0x52c)%Z).
Definition R_FPRINTF : Z := (symaddr Symbols.Ubsan.s_fprintf).
Definition R_FWRITE : Z := (symaddr Symbols.Ubsan.s_fwrite).

Definition A_ZVERSION : Z := (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x125)%Z).   (*          .rodata + 293 of the v6 UBSan image, the "1.4" string (= the plain twin's value; the       had moved it to .rodata + 381) *)
Definition A_FMT_ERR : Z := (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x5a)%Z).
Definition A_N_DEFLATEINIT : Z := (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x16)%Z).
Definition A_N_DEFLATE1 : Z := (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x148)%Z).
Definition A_N_DEFLATE2 : Z := (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x2dc)%Z).
Definition A_N_DEFLATEEND : Z := (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x73)%Z).
Definition A_N_INFLATEINIT : Z := (symaddr (Symbols.Ubsan.Sec.s_rodata + 0xa)%Z).
Definition A_N_INFLATE : Z := (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x1fd)%Z).
Definition A_N_INFLATEEND : Z := (symaddr (Symbols.Ubsan.Sec.s_rodata + 0xae)%Z).
Definition A_BAD_INFLATE : Z := (symaddr (Symbols.Ubsan.Sec.s_rodata)%Z).

Definition LX_GOT_STDERR : Z := (symaddr (Symbols.Ubsan.Sec.s_got + 0x40)%Z).
Definition LX_STDERR_PTR : Z := (symaddr Symbols.Ubsan.s_stderr).
Definition LX_STDERR_FILE : Z := (symaddr Symbols.Ubsan.s___stderr_FILE).
Definition LX_EMPTY : Z := (symaddr Symbols.Ubsan.s_oft_aligned_copy_empty).
Definition ZH_STATICS : Z := (symaddr Symbols.Ubsan.s____environ).
Definition ZL_MREPL : Z := (symaddr Symbols.Ubsan.s___malloc_replaced).
Definition ZL_RELRO_LO : Z := (symaddr Symbols.Ubsan.s_configuration_table).
Definition ZL_RELRO_HI : Z := (symaddr (Symbols.Ubsan.Sec.s_got)%Z).
Definition ZL_GOT_LO : Z := (symaddr (Symbols.Ubsan.Sec.s_got)%Z).
Definition ZL_GOT_HI : Z := (symaddr (Symbols.Ubsan.Sec.s_got + 0x88)%Z).

Definition ZS_SIZEOF : Z := 112.
Definition ZS_PUB : Z := 48.

Definition LX_PRINTF_STACK : Z := 8192.
Definition Z_DEFLATE_STACK : Z := 4096.
Definition Z_DEFLATEINIT_STACK : Z := 256 + RMALLOC_STACK.
Definition Z_DEFLATEEND_STACK : Z := 64 + RFREE_STACK.
Definition Z_INFLATEINIT_STACK : Z := 128 + RMALLOC_STACK.
Definition Z_INFLATE_STACK : Z := 1024 + RMALLOC_STACK.
Definition Z_INFLATEEND_STACK : Z := 64 + RFREE_STACK.
Definition ZH_TEST_STACK : Z := 160 + LX_PRINTF_STACK + 4096.
Definition LX_FUZZ_STACK : Z := 48 + ZH_TEST_STACK.


Definition lx_statics (m : mem) : Prop :=
  rw_cells usegs m LX_GOT_STDERR [C8 (wz LX_STDERR_PTR)]
  /\ rw_cells usegs m LX_STDERR_PTR [C8 (wz LX_STDERR_FILE)].

Definition zl_statics (m : mem) : Prop :=
  (forall a : word, ZL_RELRO_LO <= bv_unsigned a < ZL_RELRO_HI -> m a = None)
  /\ (forall a : word, ZL_GOT_LO <= bv_unsigned a < ZL_GOT_HI -> m a = None)
  /\ (exists v1 v2 : word, rw_cells usegs m ZH_STATICS [C8 v1; C8 v2])
  /\ rw_cells usegs m ZL_MREPL [C4 (wz 0)].

Definition LXW_ZH : Z * Z := (ZH_STATICS, ZH_STATICS + 16).
Definition LXW_STDERR : Z * Z := (LX_STDERR_FILE, LX_STDERR_FILE + 232).


Fixpoint rin_ivs (X : list (Z * Z)) (a : Z) : Prop :=
  match X with [] => False | iv :: X' => (fst iv <= a < snd iv) \/ rin_ivs X' a end.

Definition lx_client (LB : list block) (SP : Z) (X : list (Z * Z)) (a : Z) : Prop :=
  ~ rin_ivs X a /\ (SP <= a \/ in_block LB a \/ ((symaddr (Symbols.Ubsan.Sec.s_init_array / 4096 * 4096)%Z) <= a < 0x40000 /\ ~ ralloc_static a)).

Definition lx_pres (LB : list block) (SP : Z) (X : list (Z * Z)) (m m' : mem) : Prop :=
  forall a, 0 <= a < 2^64 -> lx_client LB SP X a ->
    m' (wa a) = m (wa a) /\ (wview usegs m (wa a) <> None -> wview usegs m' (wa a) <> None).

Lemma lx_pres_refl : forall LB SP X m, lx_pres LB SP X m m.
Proof. intros LB SP X m a _ _. auto. Qed.

Lemma lx_pres_trans : forall LB SP X m1 m2 m3,
  lx_pres LB SP X m1 m2 -> lx_pres LB SP X m2 m3 -> lx_pres LB SP X m1 m3.
Proof.
  intros LB SP X m1 m2 m3 H1 H2 a Ha Hc. destruct (H1 a Ha Hc) as [E1 W1]. destruct (H2 a Ha Hc) as [E2 W2].
  split; [congruence| auto].
Qed.

Lemma lx_pres_weaken : forall LB LB' SP SP' X X' m m',
  lx_pres LB SP X m m' -> SP <= SP' -> (forall b, In b LB' -> In b LB) -> (forall a, rin_ivs X a -> rin_ivs X' a) ->
  lx_pres LB' SP' X' m m'.
Proof.
  intros LB LB' SP SP' X X' m m' H HS HL HX a Ha [Hx Hc]. apply H; [exact Ha|].
  split; [intros Hx'; apply Hx; apply HX; exact Hx'|].
  destruct Hc as [Hc|[(b & Hb & Hr)|Hc]]; [left; lia| right; left| right; right; exact Hc].
  exists b. split; [apply HL; exact Hb|exact Hr].
Qed.

Lemma lx_pres_of_heap_pres : forall LB SP X m m', rheap_pres LB SP m m' -> lx_pres LB SP X m m'.
Proof.
  intros LB SP X m m' H a Ha [_ Hc]. apply H; [exact Ha|].
  destruct Hc as [Hc|[Hc|Hc]]; [left; exact Hc| right; right; exact Hc| right; left; exact Hc].
Qed.


Definition payload_ok (m : mem) (LB : list block) (D : Z) (d : list Z) : Prop :=
  bytes_at usegs m D (to_bytes d) /\ Forall (fun c => 0 <= c < 256) d
  /\ 0 < D /\ D + zlength d < 2^63 /\ zlength d < 2^30
  /\ (d = [] \/ exists b, In b LB /\ blk_addr b <= D /\ D + zlength d <= blk_addr b + blk_size b).


Definition lx_env (m : mem) (s : PState) (OW LB : list block) (sp tp : word) (B lo : Z) (errv canary : word) : Prop :=
  RHEAP s (OW ++ LB) m /\ lx_statics m /\ zl_statics m /\ stderr_wfile0 m /\ ssp_cells m canary
  /\ rauxv_ok m B /\ bv_unsigned sp <= B /\ B < 2^63
  /\ stk usegs m lo (bv_unsigned sp) /\ alloc_ceiling <= lo /\ GLOBALS_TOP <= lo
  /\ rw_cells usegs m (errno_addr tp) [C4 errv] /\ tp = wz RATP
  /\ mem_inv usegs m.

Definition lx_post_env (m m' : mem) (s s' : PState) (OW' LB : list block) (sp tp : word) (B lo : Z) (canary : word)
    (X : list (Z * Z)) (fc' : bv 32) : Prop :=
  (exists errv' : word, lx_env m' s' OW' LB sp tp B lo errv' canary)
  /\ frm0 fc'
  /\ lx_pres LB (bv_unsigned sp) X m m'
  /\ ps_so s' = ps_so s /\ ps_fa s' = ps_fa s.


Definition zs_pub (next_in avail_in total_in next_out avail_out total_out : Z) (pad1 pad2 : list byte) : list cell :=
  [C8 (wz next_in); C4 (wz avail_in); CB 4 pad1; C8 (wz total_in); C8 (wz next_out); C4 (wz avail_out); CB 4 pad2; C8 (wz total_out)].

Definition wint (rc : Z) : word := wz (rc mod 2^64).

Definition blk5_blocks (b : bptr * bptr * bptr * bptr * bptr) (As Aw Ap Ah Ab : Z) : list block :=
  let '(sp, wp, pp, hp, bp) := b in
  [(bp, Ab, z_dpend za); (hp, Ah, z_dhead za); (pp, Ap, z_dprev za); (wp, Aw, z_dwin za); (sp, As, z_dstate za)].

Definition iblocks (w : option bptr) (Aw : Z) (sp : bptr) (As : Z) : list block :=
  match w with Some wp => [(wp, Aw, z_wsize za)] | None => [] end ++ [(sp, As, z_isize za)].

Record zreps : Type := mkZreps {
  zr_d : mem -> Z -> list block -> DS za -> Prop;
  zr_i : mem -> Z -> list block -> IS za -> Prop;
  zr_d_frame : forall m m' S LBz ds, zr_d m S LBz ds ->
    (forall a, 0 <= a < 2^64 -> (S + ZS_PUB <= a < S + ZS_SIZEOF \/ in_block LBz a) ->
       m' (wa a) = m (wa a) /\ (wview usegs m (wa a) <> None -> wview usegs m' (wa a) <> None)) ->
    zr_d m' S LBz ds;
  zr_i_frame : forall m m' S LBz is, zr_i m S LBz is ->
    (forall a, 0 <= a < 2^64 -> (S + ZS_PUB <= a < S + ZS_SIZEOF \/ in_block LBz a) ->
       m' (wa a) = m (wa a) /\ (wview usegs m (wa a) <> None -> wview usegs m' (wa a) <> None)) ->
    zr_i m' S LBz is;
  zr_d_stream : forall m S LBz ds, zr_d m S LBz ds -> exists j : list byte, rw_cells usegs m (S + ZS_PUB) [CB 64 j];
  zr_i_stream : forall m S LBz is, zr_i m S LBz is -> exists j : list byte, rw_cells usegs m (S + ZS_PUB) [CB 64 j]
}.

Section Api.
Variable R : zreps.

Definition strm_in_frame (sp : word) (S B : Z) : Prop :=
  bv_unsigned sp <= S /\ S + ZS_SIZEOF <= B /\ S mod 8 = 0.

Definition compressBound_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (n : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m (seg_rom usegs)
    /\ (1 <= n <= ZH_MAX -> a0 = wz (z_bound za n)).

Definition compressBound_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (n : Z),
  0 <= n < 2^30 -> a0 = wz n -> mem_inv usegs m ->
  evt usegs (compressBound_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc n m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_COMPRESSBOUND) fc None m (seg_rom usegs)).

Definition deflateInit_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (S ni ai no ao : Z) (p1 p2 : list byte) (lo B : Z) (canary : word) (m : mem)
    (r : option (bptr * bptr * bptr * bptr * bptr)) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom usegs)
    /\ match r with
       | Some b => exists As Aw Ap Ah Ab,
           lx_post_env m m' s s' (blk5_blocks b As Aw Ap Ah Ab) LB sp tp B lo canary [(S, S + ZS_SIZEOF)] fc'
           /\ a0 = wint Z_OK
           /\ Buffers.start (fun i a t o b z => rw_cells usegs m' S (zs_pub i a t o b z p1 p2))
             (Private.direct in_block (zr_d R) usegs (zr_d_frame R) S (blk5_blocks b As Aw Ap Ah Ab) (d_init za)) m' ni ai no ao
       | None =>
           lx_post_env m m' s s' [] LB sp tp B lo canary [(S, S + ZS_SIZEOF)] fc'
           /\ a0 = wint Z_MEM_ERROR
           /\ Buffers.released (rw_cells usegs m' S) CB
       end.

Definition deflateInit_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (S ni ai ti no ao to : Z) (p1 p2 : list byte) (jmsg jstate : word) (jrest : list byte)
         (lo B : Z) (errv canary : word),
  lx_env m s [] LB sp tp B lo errv canary ->
  rw_cells usegs m S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 jrest]) ->
  strm_in_frame sp S B ->
  lo <= bv_unsigned sp - Z_DEFLATEINIT_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz S -> a1 = wint (-1) -> a2 = wz A_ZVERSION -> a3 = wz ZS_SIZEOF ->
  implM usegs (deflate_init lops za) s
        (deflateInit_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz Z_DEFLATEINIT_) fc None m (seg_rom usegs)).

Definition deflate_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (S D C : Z) (LBz : list block) (d out : list Z) (ds : DS za) (ai ao flush : Z) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m' p1' p2',
    let '(ds', ai', ao', bs, rc) := d_deflate za d ds ai ao flush in
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch ([(lo, bv_unsigned sp); (S, S + ZS_SIZEOF); (C + d_total_out za ds, C + d_total_out za ds + zlength bs)]
              ++ map (fun b => (blk_addr b, blk_addr b + blk_size b)) LBz) m m'
    /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ stk usegs m' lo (bv_unsigned sp)
    /\ a0 = wint rc
    /\ rw_cells usegs m' S (zs_pub (D + d_total_in za ds') ai' (d_total_in za ds') (C + d_total_out za ds') ao' (d_total_out za ds') p1' p2')
    /\ zr_d R m' S LBz ds'
    /\ u8arr usegs m' C (to_bytes (zstore out (d_total_out za ds) bs))
    /\ bytes_at usegs m' D (to_bytes d).

Definition deflate_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (S D C cl : Z) (LBz : list block) (d out : list Z) (ds : DS za) (ai ao flush : Z) (p1 p2 : list byte) (lo B : Z),
  rw_cells usegs m S (zs_pub (D + d_total_in za ds) ai (d_total_in za ds) (C + d_total_out za ds) ao (d_total_out za ds) p1 p2) ->
  zr_d R m S LBz ds ->
  bytes_at usegs m D (to_bytes d) -> Forall (fun c => 0 <= c < 256) d -> 0 < D -> D + zlength d < 2^63 ->
  u8arr usegs m C (to_bytes out) -> zlength out = cl -> 0 < C -> C + cl < 2^63 ->
  0 <= ai <= 1 -> d_total_in za ds + ai <= zlength d -> 0 <= ao <= 1 ->
  (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
  C + cl <= lo -> D + zlength d <= lo -> (C + cl <= 0x10000 \/ 0x40000 <= C) ->
  (forall b, In b LBz -> blk_addr b + blk_size b <= C \/ C + cl <= blk_addr b) ->
  (forall b, In b LBz -> blk_addr b + blk_size b <= D \/ D + zlength d <= blk_addr b) ->
  (D + zlength d <= C \/ C + cl <= D) ->
  d_total_out za ds + zlength (snd (fst (d_deflate za d ds ai ao flush))) <= cl ->
  zl_statics m ->
  strm_in_frame sp S B -> stk usegs m lo (bv_unsigned sp) -> alloc_ceiling <= lo -> GLOBALS_TOP <= lo ->
  lo <= bv_unsigned sp - Z_DEFLATE_STACK -> bv_unsigned sp mod 16 = 0 -> bv_unsigned sp <= B -> B < 2^63 ->
  mem_inv usegs m ->
  a0 = wz S -> a1 = wz flush ->
  evt usegs (deflate_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc S D C LBz d out ds ai ao flush lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_DEFLATE) fc None m (seg_rom usegs)).

Definition deflateEnd_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (S : Z) (lo B : Z) (canary : word) (m : mem)
    (r : unit) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom usegs)
    /\ lx_post_env m m' s s' [] LB sp tp B lo canary [(S, S + ZS_SIZEOF)] fc'
    /\ a0 = wint Z_OK
    /\ (exists j : list byte, rw_cells usegs m' S [CB 112 j]).

Definition deflateEnd_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (S : Z) (b : bptr * bptr * bptr * bptr * bptr) (As Aw Ap Ah Ab : Z) (ds : DS za)
         (ni ai ti no ao to : Z) (p1 p2 : list byte) (lo B : Z) (errv canary : word),
  lx_env m s (blk5_blocks b As Aw Ap Ah Ab) LB sp tp B lo errv canary ->
  rw_cells usegs m S (zs_pub ni ai ti no ao to p1 p2) ->
  zr_d R m S (blk5_blocks b As Aw Ap Ah Ab) ds ->
  d_end za ds = Z_OK ->
  strm_in_frame sp S B ->
  lo <= bv_unsigned sp - Z_DEFLATEEND_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz S ->
  implM usegs (deflate_end lops b) s
        (deflateEnd_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz Z_DEFLATEEND) fc None m (seg_rom usegs)).

Definition inflateInit_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (S ni ai no ao : Z) (p1 p2 : list byte) (lo B : Z) (canary : word) (m : mem)
    (r : option bptr) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom usegs)
    /\ match r with
       | Some p => exists As,
           lx_post_env m m' s s' (iblocks None 0 p As) LB sp tp B lo canary [(S, S + ZS_SIZEOF)] fc'
           /\ a0 = wint Z_OK
           /\ Buffers.start (fun i a t o b z => rw_cells usegs m' S (zs_pub i a t o b z p1 p2))
             (Private.direct in_block (zr_i R) usegs (zr_i_frame R) S (iblocks None 0 p As) (i_init za)) m' ni ai no ao
       | None =>
           lx_post_env m m' s s' [] LB sp tp B lo canary [(S, S + ZS_SIZEOF)] fc'
           /\ a0 = wint Z_MEM_ERROR
           /\ Buffers.released (rw_cells usegs m' S) CB
       end.

Definition inflateInit_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (S ni ai ti no ao to : Z) (p1 p2 : list byte) (jmsg jstate : word) (jrest : list byte)
         (lo B : Z) (errv canary : word),
  lx_env m s [] LB sp tp B lo errv canary ->
  rw_cells usegs m S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 jrest]) ->
  strm_in_frame sp S B ->
  lo <= bv_unsigned sp - Z_INFLATEINIT_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz S -> a1 = wz A_ZVERSION -> a2 = wz ZS_SIZEOF ->
  implM usegs (lib_malloc lops (z_isize za)) s
        (inflateInit_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz Z_INFLATEINIT_) fc None m (seg_rom usegs)).

Definition i_wants (comprc : list Z) (is : IS za) (w : option bptr) : bool :=
  i_wants_window za comprc is && (match w with None => true | Some _ => false end).
Definition i_ok (comprc : list Z) (is : IS za) (w r : option bptr) : bool :=
  if i_wants comprc is w then (match r with Some _ => true | None => false end) else true.
Definition i_window (comprc : list Z) (is : IS za) (w r : option bptr) : option bptr :=
  if i_wants comprc is w then r else w.

Definition inflate_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (S C U : Z) (comprc uc : list Z) (is : IS za) (w : option bptr) (Aw : Z) (sp_ : bptr) (As : Z)
    (lo B : Z) (canary : word) (m : mem)
    (r : option bptr) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m' p1' p2' Aw' ni',
    let '(is', ai', ao', bs, rc) := i_inflate za comprc is 1 1 (i_ok comprc is w r) in
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom usegs)
    /\ lx_post_env m m' s s' (iblocks (i_window comprc is w r) Aw' sp_ As) LB sp tp B lo canary
                   [(S, S + ZS_SIZEOF); (U + i_total_out za is, U + i_total_out za is + zlength bs)] fc'
    /\ (w <> None -> Aw' = Aw)
    /\ a0 = wint rc
    /\ rw_cells usegs m' S (zs_pub ni' ai' (i_total_in za is') (U + i_total_out za is') ao' (i_total_out za is') p1' p2')
    /\ (rc = Z_OK -> ni' = C + i_total_in za is')
    /\ zr_i R m' S (iblocks (i_window comprc is w r) Aw' sp_ As) is'
    /\ u8arr usegs m' U (to_bytes (zstore uc (i_total_out za is) bs)).

Definition inflate_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (S C U cl size : Z) (comprc uc : list Z) (is : IS za)
         (w : option bptr) (Aw : Z) (sp_ : bptr) (As : Z) (p1 p2 : list byte) (lo B : Z) (errv canary : word),
  lx_env m s (iblocks w Aw sp_ As) LB sp tp B lo errv canary ->
  rw_cells usegs m S (zs_pub (C + i_total_in za is) 1 (i_total_in za is) (U + i_total_out za is) 1 (i_total_out za is) p1 p2) ->
  zr_i R m S (iblocks w Aw sp_ As) is ->
  (exists b, In b LB /\ blk_addr b = C /\ blk_size b = cl) -> u8arr usegs m C (to_bytes comprc) -> zlength comprc = cl ->
  Forall (fun c => 0 <= c < 256) comprc ->
  (exists b, In b LB /\ blk_addr b = U /\ blk_size b = size) -> u8arr usegs m U (to_bytes uc) -> zlength uc = size ->
  0 <= i_total_in za is < cl -> 0 <= i_total_out za is < size ->
  (U + size <= C \/ C + cl <= U) ->
  strm_in_frame sp S B ->
  lo <= bv_unsigned sp - Z_INFLATE_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz S -> a1 = wz Z_NO_FLUSH ->
  implM usegs (if i_wants comprc is w then lib_malloc lops (z_wsize za) else ret lops None) s
        (inflate_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S C U comprc uc is w Aw sp_ As lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz Z_INFLATE) fc None m (seg_rom usegs)).

Definition inflateEnd_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (S : Z) (lo B : Z) (canary : word) (m : mem)
    (r : unit) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom usegs)
    /\ lx_post_env m m' s s' [] LB sp tp B lo canary [(S, S + ZS_SIZEOF)] fc'
    /\ a0 = wint Z_OK
    /\ Buffers.released (rw_cells usegs m' S) CB.

Definition inflateEnd_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (S : Z) (is : IS za) (w : option bptr) (Aw : Z) (sp_ : bptr) (As : Z)
         (ni ai ti no ao to : Z) (p1 p2 : list byte) (lo B : Z) (errv canary : word),
  lx_env m s (iblocks w Aw sp_ As) LB sp tp B lo errv canary ->
  rw_cells usegs m S (zs_pub ni ai ti no ao to p1 p2) ->
  zr_i R m S (iblocks w Aw sp_ As) is ->
  i_end za is = Z_OK ->
  strm_in_frame sp S B ->
  lo <= bv_unsigned sp - Z_INFLATEEND_STACK -> bv_unsigned sp mod 16 = 0 ->
  frm0 fc ->
  a0 = wz S ->
  implM usegs (bind lops (lib_free lops w) (fun _ => lib_free lops (Some sp_))) s
        (inflateEnd_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz Z_INFLATEEND) fc None m (seg_rom usegs)).

Definition zlib_ok : Prop :=
  compressBound_stmt /\ deflateInit_stmt /\ deflate_stmt /\ deflateEnd_stmt
  /\ inflateInit_stmt /\ inflate_stmt /\ inflateEnd_stmt.

End Api.


Definition rfuzz_one_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (D : Z) (d : list Z) (lo B : Z) (canary : word) (m : mem)
    (r : Z) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m' LK,
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom usegs)
    /\ lx_post_env m m' s s' LK LB sp tp B lo canary [LXW_ZH; LXW_STDERR] fc'
    /\ (length LK <= 2)%nat
    /\ r = 0 /\ a0 = wz 0
    /\ payload_ok m' LB D d.

Definition rfuzz_one_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (D : Z) (d : list Z) (lo B : Z) (errv canary : word),
  RHEAP s LB m -> lx_statics m -> zl_statics m -> stderr_wfile0 m -> ssp_cells m canary ->
  rauxv_ok m B -> bv_unsigned sp <= B -> B < 2^63 ->
  stk usegs m lo (bv_unsigned sp) -> alloc_ceiling <= lo -> GLOBALS_TOP <= lo -> lo <= bv_unsigned sp - LX_FUZZ_STACK ->
  rw_cells usegs m (errno_addr tp) [C4 errv] -> tp = wz RATP ->
  mem_inv usegs m ->
  bv_unsigned sp mod 16 = 0 ->
  payload_ok m LB D d ->
  frm0 fc ->
  a0 = wz D -> a1 = wz (zlength d) ->
  implM usegs (fuzz_one lops za d) s
        (rfuzz_one_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB D d lo B canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz LX_FUZZ) fc None m (seg_rom usegs)).
End WithCeiling0.
