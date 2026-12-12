(* CLONE at zlib DEFAULT allocator words, haR -> haI in code only (pc-inflate                         ,                  (R)): from W5AR/G/Zg_stoA_defs.v md5                                 ; global table               (0 hits); per-file table -. Comments below are the source's, unchanged. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* W5AR geo mover (mmap-port           ): W5A/A/Zg_stoA_defs.v md5                                  *)
(* w5a-carry (            ): A/Zg_stoA_defs.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta 3f1290257ab294c3a41b63d3cb2446a8 *)
(* [comment removed for export] *)
(* mmap-port            (          s3, DEV): zlib 1.4 ASan deflate_stored (entry        , img-asan14.dis l.90856):
   the 1.4 control points, the 27-slot frame at sp - 320 (unit-d's census: 24 slots fixed by the prologue, 3 late:
   168 / 192 / 200), and the 1.4 head registers. Labels:        's walk-stored-n3v2 PERPC map where it is right; the
   used section, the returns, MC7_RA, FILLJ, RETL and EPIBU placed by reading the 1.4 code (                    ). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac ImageA Arr RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.P.Z_kit plain_halts.P.Z_dview asan_agrees.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface DeflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_ifaceA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepGs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_dioG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.Zr_dinit_ifaceAR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_envL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_envG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_fwmodelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_slowframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_fastframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Notation gsh a := (Z.shiftr a 3 + SHB).

Definition STA_HEAD : Z := 0x8e174.
Definition STA_LATCH : Z := 0x8e16c.
Definition STA_TSB1_RA : Z := 0x8e2ac.
Definition STA_FB1_RA : Z := (symaddr (Symbols.Asan.s_deflate_stored + 0x3d8)%Z).
Definition STA_MC1_RA : Z := 0x8e444.
Definition STA_DISP : Z := (symaddr (Symbols.Asan.s_deflate_stored + 0x4fc)%Z). (* the left dispatch `bne s2,s7` (1.3.1's DISP         is its left test too) *)
Definition STA_MC2_RA : Z := 0x8e59c.
Definition STA_RDO : Z := (symaddr (Symbols.Asan.s_deflate_stored + 0x638)%Z).
Definition STA_MC3_RA : Z := 0x8e6b0.
Definition STA_AD1_RA : Z := (symaddr (Symbols.Asan.s_deflate_stored + 0x734)%Z).
Definition STA_BRK0 : Z := (symaddr (Symbols.Asan.s_deflate_stored + 0x930)%Z).
Definition STA_BRK : Z := (symaddr (Symbols.Asan.s_deflate_stored + 0x934)%Z).
(* 1.4 lays the used section out in a new order: the slide / append branch first, then used >= w_size. Each label
   names the same ROLE as its 1.3.1 namesake (r2,         r1 had assigned them by address order, which swapped
   roles): MC4_RA = after the slide memcpy, APP = the append block, MC5_RA = after the append memcpy, SUPP = the
   used >= w_size block, MC6_RA = after its memcpy, LASTT = the high_water update (the target of used == 0). *)
Definition STA_MC4_RA : Z := (symaddr (Symbols.Asan.s_deflate_stored + 0xa04)%Z).
Definition STA_APP : Z := (symaddr (Symbols.Asan.s_deflate_stored + 0xa6c)%Z).
Definition STA_MC5_RA : Z := (symaddr (Symbols.Asan.s_deflate_stored + 0xac4)%Z).
Definition STA_SUPP : Z := (symaddr (Symbols.Asan.s_deflate_stored + 0xb20)%Z).
Definition STA_MC6_RA : Z := (symaddr (Symbols.Asan.s_deflate_stored + 0xb6c)%Z).
Definition STA_USEDJ : Z := (symaddr (Symbols.Asan.s_deflate_stored + 0xba8)%Z).
Definition STA_LASTT : Z := (symaddr (Symbols.Asan.s_deflate_stored + 0xbd0)%Z).
Definition STA_RET1 : Z := (symaddr (Symbols.Asan.s_deflate_stored + 0xc5c)%Z).
Definition STA_RET3 : Z := (symaddr (Symbols.Asan.s_deflate_stored + 0xc64)%Z).
Definition STA_FILL : Z := 0x8ec68.
Definition STA_MC7_RA : Z := (symaddr (Symbols.Asan.s_deflate_stored + 0xd44)%Z).
Definition STA_FILLJ : Z := (symaddr (Symbols.Asan.s_deflate_stored + 0xdc0)%Z).
Definition STA_MC8_RA : Z := (symaddr (Symbols.Asan.s_deflate_stored + 0xe58)%Z).
Definition STA_AD2_RA : Z := (symaddr (Symbols.Asan.s_deflate_stored + 0xebc)%Z).
Definition STA_HW2 : Z := (symaddr (Symbols.Asan.s_deflate_stored + 0xf98)%Z).
Definition STA_FIN : Z := (symaddr (Symbols.Asan.s_deflate_stored + 0xfd0)%Z).
Definition STA_BLK : Z := (symaddr (Symbols.Asan.s_deflate_stored + 0x10a0)%Z).
Definition STA_TSB2_RA : Z := (symaddr (Symbols.Asan.s_deflate_stored + 0x1110)%Z).
Definition STA_FB2_RA : Z := (symaddr (Symbols.Asan.s_deflate_stored + 0x1154)%Z).
Definition STA_MC9_RA : Z := (symaddr (Symbols.Asan.s_deflate_stored + 0x11cc)%Z).
(* 1.4: a returning last block (finish_done at RET3, finish_started at        ) stores bi_used = 8 at EPIBU. *)
Definition STA_EPIBU : Z := (symaddr (Symbols.Asan.s_deflate_stored + 0x127c)%Z).
Definition STA_RETL : Z := (symaddr (Symbols.Asan.s_deflate_stored + 0x1288)%Z).
Definition STA_EPI : Z := 0x8f274.

(* 1.4: 27 slots at sp + 0 .. 208 (1.3.1: 31 at 0 .. 240); three are stored late (168: s3 at        , 192: s2 at
          , 200: s0 at        ), so the frame takes three binders. *)
Definition stoA_slots (L : dlay) (wsG hsG lbG : Z) (flush used0 : Z) (j168 j192 j200 : word) : list cell :=
  let s := dl_As L in
  [C8 (wz (Z.land (s + 5940) 7 + 3)); C8 (wz (Z.land (s + 172) 7 + 3)); C8 (wz (gsh (s + 24))); C8 (wz (s + 24));
   C8 (wz used0); C8 (wz (s + 80)); C8 (wz (gsh (s + 80))); C8 (wz s); C8 (wz (s + 40)); C8 (wz (s + 16));
   C8 (wz (s + 5928)); C8 (wz (gsh s)); C8 (wz 65534); C8 (wz (mbG wsG lbG)); C8 (wz (gsh (s + 5940)));
   C8 (wz (s + 5940)); C8 (wz (s + 96)); C8 (wz 65535); C8 (wz flush); C8 (wz (s + 172)); C8 (wz (gsh (s + 172)));
   C8 j168; C8 (wz (s + 152)); C8 (wz (gsh (s + 152))); C8 j192; C8 j200; C8 (wz SHB)].

Definition stoA_saved (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Definition stoRA (L : dlay) (sp : Z) (gp tp : word) (x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x24 x28 x29 x30 x31 : word) : bvmap 5 word :=
  let s := dl_As L in
  (* 1.4 head (       ): s1 = s + 96, s7 = gsh s, s8 = 65535, s9 = SHB, s10 = s + 5928, s11 = s; every back edge
     (       ,        ,        ) reloads them from their slots. s0 / s2 / s3 / s5 / s6 are dead at the head (each
     iteration writes them before reading). The parameter list is 1.3.1's, so unit-d's frozen kits apply as they
     stand: the binder named x24 now carries s6 (x22), since s8 is fixed. *)
  mkR x1 (wz (sp + -320)) gp tp x5 x6 x7 x8 (wz (s + 96)) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x24 (wz (gsh s)) (wz 65535) (wz SHB) (wz (s + 5928)) (wz s)
      x28 x29 x30 x31.

Lemma sto_c72 : forall flush, 0 <= flush <= 5 ->
  Z.b2z (Z.land (flush + -4) 18446744073709551615 <? 1) = (if flush =? Z_FINISH then 1 else 0).
Proof.
  intros flush H.
  assert (C : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5) by lia.
  destruct C as [-> |[-> |[-> |[-> |[-> | ->]]]]]; reflexivity.
Qed.

Lemma stoA_wclient : forall {wsG hsG lbG : Z} (RT : rt_sig) (Σ : rts RT) L rest0 lo sp,
  (forall c, In c (dchunksAG L wsG hsG lbG) -> In c (rt_live RT Σ)) ->
  (shome (rt_live RT Σ) (rt_frames RT Σ) (dchunksAG L wsG hsG lbG) (dl_S L)) ->
  (rest0 = [] \/ in_chunk (rt_live RT Σ) (dl_NO L) (Z.of_nat (length rest0))) ->
  sp <= USTACK_TOP ->
  wclient (slow_W L wsG hsG lbG rest0 lo sp) (rt_live RT Σ) (rt_frames RT Σ) lo.
Proof.
  intros wsG hsG lbG RT Σ L rest0 lo sp LV HOME INO TOP lo' hi' x Hin Hx. unfold slow_W in Hin.
  destruct Hin as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; inversion E; subst lo' hi'.
  - left. lia.
  - home_ac.
  - right; right; left. exists (dl_As L), 5968. split; [apply LV; do 4 right; left; reflexivity| lia].
  - right; right; left. exists (dl_Aw L), (2 * wsG). split; [apply LV; do 3 right; left; reflexivity| lia].
  - right; right; left. exists (dl_Ap L), (2 * wsG). split; [apply LV; do 2 right; left; reflexivity| lia].
  - right; right; left. exists (dl_Ah L), (2 * hsG). split; [apply LV; right; left; reflexivity| lia].
  - right; right; left. exists (dl_Ab L), (4 * lbG). split; [apply LV; left; reflexivity| lia].
  - destruct INO as [E0|(p & kk & INp & P1 & P2)]; [rewrite E0 in Hx; cbn in Hx; lia|].
    right; right; left. exists p, kk. split; [exact INp| lia].
Qed.
