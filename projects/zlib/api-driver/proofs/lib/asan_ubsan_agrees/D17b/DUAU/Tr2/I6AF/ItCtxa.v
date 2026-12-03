(*            (shared C5               , rules                ):                            ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                           1 border Require(s) re-pointed at the twin's D17b/ texts, 2 line(s) changed; nothing else differs *)
(* b1 (                ), seat of             ,             ItCtxa on the both image (ASan + UBSan). The both
   prologue keeps the ASan offsets up to + 0x15c (the fake-stack call at + 0x80, its return + 0x84, F chosen at
   + 0xbc, the memset call at + 0x158); the common return path is + 0xcc0. The both frame is 256 bytes (b2's ITFR_a):
   the aligned sp is usp - 256 or usp - 272; its slots are the both ones (FS_*: read from the both listing; the
   names of the ASan slots that the both code does not have are gone, the new ones are added). The record itp is
   kept word for word: no text of the walk uses it, and it is not b2's both contract (Both/J6A/Callee6ia.v states
   that one; it has premises this record does not name). *)
(* I6AF (       ,           ,          ): the footprint-form copy of        's              (       ,         ). *)
(* pc-inflate (ASan (B),           ): the walk context of ASan inflate_table (J6A/Callee6ia.itable_run6a r2). The
   premises as one record [itp] (       's iff_pre pattern), the register / frame-slot names of the map
   (                    ), and the code addresses of the walk's stops. Statement-level only: no walking here. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InftreesCoverage.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Callee6i.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import Rod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import Callee6ia.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
Variable AHEAPa : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout ->
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint ->
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate ->
                  list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock -> (word -> option byte) -> Prop.

(** the code addresses the walk stops at (offsets from the map) *)
Definition IT_SMCALL : Z := (addr! (AddrAU.f_inflate_table + 0x80)).     (* jal __asan_stack_malloc_2 *)
Definition IT_SMRET : Z := (addr! (AddrAU.f_inflate_table + 0x84)).      (* after it *)
Definition IT_FRAME : Z := (addr! (AddrAU.f_inflate_table + 0xbc)).      (* F chosen: 144(s1) = F *)
Definition IT_MSCALL : Z := (addr! (AddrAU.f_inflate_table + 0x158)).    (* jal __asan_memset *)
Definition IT_MSRET : Z := (addr! (AddrAU.f_inflate_table + 0x15c)).     (* after it: the count loop *)
Definition IT_RET : Z := (addr! (AddrAU.f_inflate_table + 0xcc0)).       (* the common return path, a0 = the return value *)

(** the frame slots off the aligned sp s1 (both: read from the listing of the type switch, the fill set-up and a
    trip) *)
Definition FS_EXTRA : Z := 16.
Definition FS_TSH : Z := 24.      (* shadow_of (&table) *)
Definition FS_MASK : Z := 32.
Definition FS_USED : Z := 40.
Definition FS_BASE : Z := 48.
Definition FS_FLAG : Z := 56.     (* type is LENS or DISTS: base and extra are not NULL *)
Definition FS_SCR : Z := 64.      (* a trip's scratch: (len - drop) << 8 *)
Definition FS_MATCH : Z := 72.
Definition FS_NWORK : Z := 80.    (* ~work, for the wrap checks *)
Definition FS_LOW : Z := 88.
Definition FS_CURR : Z := 96.
Definition FS_SYM : Z := 104.
Definition FS_NCOUNT : Z := 112.  (* ~count, for the wrap checks *)
Definition FS_TABLE : Z := 120.   (* &table, the a3 argument *)
Definition FS_F : Z := 144.       (* the frame base F *)

(** the premises of itable_run6a, as one record *)
Record itp (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout)
           (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint)
           (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate)
           (LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock)
           (M : word -> option byte) (R : bvmap 5 word) (ty : codetype)
           (S lo codes nx bits pb usp : Z) (ra : word) (lens tbl work : arr) : Prop := ITP {
  itp_a0 : getr R 10 = zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.cty6 ty);
  itp_a1 : getr R 11 = zw (S + 168 + 2 * lo);
  itp_a2 : getr R 12 = zw codes;
  itp_a3 : getr R 13 = zw (S + 160);
  itp_a4 : getr R 14 = zw pb;
  itp_a5 : getr R 15 = zw (S + 808);
  itp_sp : getr R 2 = zw usp;
  itp_ra : getr R 1 = ra;
  itp_ret : ret_ok ra;
  itp_pb : pb = S + 136 \/ pb = S + 140;
  itp_S : 0 < S /\ S + 7176 < 2 ^ 63;
  itp_S16 : S mod 16 = 0;
  itp_offimg : offimg_a S 7176;
  itp_mapS : mapped M S 7176;
  itp_rod : rod6a_clear M;
  itp_tp : getr R 4 = zw RATP_A;
  itp_usp : ATOP + 4096 + ITSTK_a <= usp /\ usp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L;
  itp_usp16 : usp mod 16 = 0;
  itp_Susp : S + 7176 <= usp - ITSTK_a;
  itp_mapstk : mapped M (usp - ITSTK_a) ITSTK_a;
  itp_heap : AHEAPa L RNG st LB M;
  itp_uar : uar_on s6a_segs M;
  itp_shb : shbase_ok s6a_segs M;
  itp_meminv : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv s6a_segs M;
  itp_shzS : shz0 s6a_segs M S 7176;
  itp_shzstk : stk_shz0 s6a_segs M usp ITSTK_a;
  itp_amS : amem_rng S 7176;
  itp_amstk : amem_rng (usp - ITSTK_a) ITSTK_a;
  itp_llens : arr_len lens = 320;
  itp_ltbl : arr_len tbl = 1444;
  itp_lwork : arr_len work = 288;
  itp_clens : cells s6a_segs M (S + 168) 2 2 320 (arr_get lens);
  itp_ctbl : cells s6a_segs M (S + 1384) 4 4 1444 (arr_get tbl);
  itp_cwork : cells s6a_segs M (S + 808) 2 2 288 (arr_get work);
  itp_cnx : cell s6a_segs M (S + 160) 8 (S + 1384 + 4 * nx);
  itp_cpb : cell s6a_segs M pb 4 bits;
  itp_blens : forall i, 0 <= i < 320 -> 0 <= arr_get lens i < 65536;
  itp_btbl : forall i, 0 <= i < 1444 -> 0 <= arr_get tbl i < 2 ^ 32;
  itp_bwork : forall i, 0 <= i < 288 -> 0 <= arr_get work i < 65536;
  itp_lo : 0 <= lo /\ lo + codes <= 320 /\ 0 <= codes <= 288;
  itp_l15 : forall s, 0 <= s < codes -> arr_get lens (lo + s) <= 15;
  itp_codes : ty = CODES -> codes <= 19 /\ bits = 7 /\ (forall s, 0 <= s < codes -> arr_get lens (lo + s) <= 7);
  itp_dists : ty = DISTS -> codes <= 32;
  itp_bits : 1 <= bits <= 15;
  itp_nx : 0 <= nx /\ nx + InftreesCoverage.it_room ty <= 1444
}.

(** the aligned sp s1 of the prologue: usp - 256 or usp - 272 *)
Definition it_s1 (usp : Z) : Z := Z.land (usp - ITFR_a) (-32).

Lemma it_s1_range : forall usp, usp mod 16 = 0 -> 0 <= usp - ITFR_a ->
  (it_s1 usp = usp - 256 \/ it_s1 usp = usp - 272) /\ it_s1 usp mod 32 = 0.
Proof.
  intros usp H16 H0. unfold it_s1, ITFR_a.
  assert (E : forall x, Z.land x (-32) = 32 * (x / 32)).
  { intros x. change (-32) with (Z.lnot 31). rewrite <- Z.ldiff_land. change 31 with (Z.ones 5).
    rewrite Z.ldiff_ones_r by lia. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. change (2 ^ 5) with 32. lia. }
  rewrite E.
  pose proof (Z.div_mod (usp - 256) 32 ltac:(lia)) as D1. pose proof (Z.mod_pos_bound (usp - 256) 32 ltac:(lia)) as B1.
  pose proof (Z.div_mod usp 16 ltac:(lia)) as D2.
  split; [lia|]. rewrite Z.mul_comm, Z.mod_mul by lia. reflexivity.
Qed.

End FXG.
