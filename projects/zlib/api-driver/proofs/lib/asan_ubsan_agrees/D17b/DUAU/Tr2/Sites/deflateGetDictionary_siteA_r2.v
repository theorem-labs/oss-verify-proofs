(* EDITION 2 (                                ; SUPERSEDES         ;                   ): ONE premise added after premise 10, the
   locals band's shadow writable (ShadowWrA.shw over [ac_fr F + A_TR_LOCALS, + A_TR_LOCALS_N)): GETD's slice_okA for the
   dlen word needs asan_win's 64-aligned window of 8 writable shadow bytes, premise 10 gives one; the arm has the band
   from arm_stmtA's pscratchA (ASpFrame.fkband_cells) and keeps it writable through its own stores (wmono).
   ROOTS: ed.1 users: AU_A07's draft only (no importer in      ; no INDEX row names it). *)
(*                       , APPROVED by                    (premise list         premises 1-11, binders, conclusion and the
   post as stated, presFA over the dlen word only: the dictionary buffer is a library-arena block, not a client range)
   (                                           ;                   ):
   AU SITE deflateGetDictionary_siteA_r2, module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflateGetDictionary_siteA_r2.
   The deflateGetDictionary call of AU ARM 7 (OP_DEF_GETDICT), the AU twin of                                          (         ,
           ; proof                ), word for word except what the AU build forces:
   - the arm's context and relation: actx_siteA F / fpA F RNG and MemInvAc in place of pactx_ok / MemInvPc; the call in the
     footprint form (LibA.ExecF.evtF psegs RNG), as ZdStmt2A.deflateGetDictionary_stmtA (the AU library contract,      );
     RTlsA.RATP_A; the entry ZdStmt2A.A_DEFLATEGETDICTIONARY (one home,    );
   - THE dlen WORD: on r2 dsl_step is inlined in target_run; arm 7's dlen local lives in target_run's fake frame, in the
     locals band (ASpFrame.A_TR_LOCALS), at ac_fr F + 160 (s5; my walk AU_A07_walk.v au_s1a), and the arm unpoisons its
     shadow byte shadow_of (ac_fr F) + 20 to 4 just before the call (use-after-scope: 0xf8 -> 4 -> 0xf8). So the premise
     and the post carry that byte at 4 (deflateGetDictionary's ASan check on its 4-byte store `*dictLength = len`);
   - THE sc_dict WORD: on ASan sc_dict is its own global (ArmStmtA.scratch_okA r7: AddrAU.d_sc_dict; the arm loads it
     through slot 416 = ASpFrame ta_scd, A_SCD_BASE + 1240 = AddrAU.d_sc_dict) in place of U's PDSL_STATICS + 24;
        's [0 <= sdict < 2^64] kept word for word;
   - the post keeps the relation as MemInvAc at the same (d, s, c) and states presFA over the dlen word only (du: presP).
   r2 AU code (symbol + offset; AU_A07_walk.v): `ld a1,416(s1) ; ld a1,1240(a1) ; beqz a1 ; mv a2,s5 ; jal
   deflateGetDictionary` at target_run+0x12f8 .. +0x1308, return target_run+0x130c; a0 = the slot's word, a1 = sdict,
   a2 = ac_fr F + 160, sp = ac_sp F. Use as a Section Hypothesis named deflateGetDictionary_siteA_r2 :
   deflateGetDictionary_siteA_r2_stmt librep hp AI glob_shzA. STATEMENT ONLY. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState DeflateApi2.
Import -(notations) ZIface DeflateState InflateState DeflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState PropExec FP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowWrA ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdStmt2A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Module DSt := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.

(** arm 7's dlen local: target_run's fake frame + 160 (inside the locals band [ac_fr F + 32, ac_fr F + 480)) and its
    shadow byte (shadow_of (ac_fr F) + 160 / 8) *)
Definition A_DGD_DLEN_OFF : Z := 160.
Definition A_DGD_DLEN_SHB : Z := 20.

Section DgdSiteA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.

  (** the post: back at ra = x1 with a0 = rc; the relation at the same (d, s, c); the dlen word and its unpoisoned
      shadow byte; the dictionary at sc_dict's payload; everything an arm keeps outside the dlen word (du's dgd_postO) *)
  Definition dgd_postA (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (s : PStateA)
      (m : mem) (c : vmc) (ds : deflate_state) (sdict : Z) (jl : word) (FR : bvmap 5 word)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (ms' : machine_state) : Prop :=
    let '(rcv, dd) := deflateGetDictionary_m ds in
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (fc' : bv 32) (m' : mem),
      ms' = MState.MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 x8 x9 (Z_to_bv 64 rcv) a1 a2 a3 a4 a5 a6 a7
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR (MState.ret_pc x1) fc' None m' (PropExec.seg_rom psegs)
      /\ FP.frm0 fc' /\ -2^31 <= rcv < 2^31
      /\ MemInvAc librep hp AI glob_shzA F RNG d s m' c
      /\ rw_cells psegs m' (ac_fr F + A_DGD_DLEN_OFF) [C4 (if rcv =? Z_OK then Z_to_bv 64 (zlength dd) else jl)]
      /\ rw_cells psegs m' (shadow_of (ac_fr F) + A_DGD_DLEN_SHB) [C1 (Z_to_bv 8 4)]
      /\ zlength dd <= 32768 /\ Forall (fun b => 0 <= b < 256) dd
      /\ rw_cells psegs m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_dict [C8 (Z_to_bv 64 sdict)]
      /\ Mem.bytes_at psegs m' sdict (to_bytes dd)
      /\ presFA AI F (fun a => ac_fr F + A_DGD_DLEN_OFF <= a < ac_fr F + A_DGD_DLEN_OFF + 4) m m'.

  (** THE SITE: deflateGetDictionary(strm = slot's z_stream, sc_dict, &dlen = ac_fr F + 160) from inlined arm 7 at
      sp = ac_sp F, the relation at [m] with V's cell record [c], slot [slot] a K_DEF stream whose patch-13x test is false *)
  Definition deflateGetDictionary_siteA_r2_stmt : Prop :=
    forall (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
           (slot : N) (z : zstrm) (ds : deflate_state) (hnv sdict : Z) (jl : word)
           (x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      actx_siteA F -> fpA F RNG -> MemInvAc librep hp AI glob_shzA F RNG d s m c ->
      (slot < 16)%N -> nthN slot (DSt.d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |} ->
      dslp_win13 ds = false ->
      rw_cells psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_dict [C8 (Z_to_bv 64 sdict)] -> 0 <= sdict < 2^64 ->
      rw_cells psegs m (ac_fr F + A_DGD_DLEN_OFF) [C4 jl] ->
      rw_cells psegs m (shadow_of (ac_fr F) + A_DGD_DLEN_SHB) [C1 (Z_to_bv 8 4)] ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw psegs m
        (ac_fr F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS_N ->
      bv_unsigned x1 mod 2 = 0 -> FP.frm0 fc ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG
        (dgd_postA F RNG d s m c ds sdict jl FR x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
        (MState.MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9
                 (wz (nthN slot (pws c) 0)) (wz sdict) (wz (ac_fr F + A_DGD_DLEN_OFF)) x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmt2A.A_DEFLATEGETDICTIONARY) fc None m (PropExec.seg_rom psegs)).
End DgdSiteA.
