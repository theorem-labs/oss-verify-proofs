(*                         (row AU_A17,                     ; R3,     ): STATEMENT,        by                       on draft r1
            (route: arm 17 calls this arm-level site, the IGD contract lives in the site's proof, as arm 7). This edition
   adds ONLY its condition's comment at A_IGD_DLEN_OFF / A_IGD_DLEN_SHB (the walk citation;      named constants, defined once).
   Home                                                  (sites/au/inflateGetDictionary_siteA_r2.TAKEN). *)
(*                         (draft r1 header, kept):
   AU SITE inflateGetDictionary_siteA_r2, module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.inflateGetDictionary_siteA_r2.
   The inflateGetDictionary call of AU ARM 17 (OP_INF_GETDICT), the AU twin of                                          (         ;
   placed                  , proof       ), carried EXACTLY as             carried the deflate DU twin
                                            into the placed AU site deflateGetDictionary_siteA_r2 (ed.2,                    /
         ): this text is that AU text with the DU inflate-vs-deflate differences applied, and nothing else:
   - deflate -> inflate: K_DEF / ZO_def z ds -> K_INF / ZO_inf z ist, DeflateApi2.deflateGetDictionary_m ds ->
     InflateApi2.inflateGetDictionary_m ist, NO dslp_win13 premise (the DU inflate twin has none: no patch-13x test on inflate);
     the entry is the AU inflate contract's A_igdStmt.A_IGD (= AddrAU.f_inflateGetDictionary; one home,    );
   - THE dlen WORD of arm 17: in target_run's fake frame at ac_fr F + 240 (the arm reads its address from slot 216:
     `ld s3,216(s1) ; mv a2,s3`;          's AU_A17_walk.v au_s1a / au_s1b), shadow byte shadow_of (ac_fr F) + 30, which the
     arm unpoisons to 4 before the call (`li a1,4 ; sb a1,30(s7)`) and poisons to 0xf8 after (use-after-scope), so the premise
     and the post carry that byte at 4 (inflateGetDictionary's ASan check on its 4-byte store `*dictLength = ..`);
   - everything else is the AU deflate site's AU form: actx_siteA F / fpA F RNG and MemInvAc in place of pactx_ok / MemInvPc,
     the footprint call form (LibA.ExecF.evtF psegs RNG), RTlsA.RATP_A, the sc_dict cell AddrAU.d_sc_dict (   's
     [0 <= sdict < 2^64] kept), the locals band's shadow writable (ed.2's premise), the post's presFA over the dlen word only.
   DU-TWIN PREMISE CHECK (    ; DU inflateGetDictionary_siteO_r2_stmt premise -> this text): pactx_ok F -> actx_siteA F, fpA F RNG;
   MemInvPc librep hp F d st m c -> MemInvAc librep hp AI glob_shzA F RNG d s m c; (slot < 16)%N kept; the K_INF slot kept;
   rw_cells (PDSL_STATICS + 24) [C8 sdict] -> rw_cells AddrAU.d_sc_dict [C8 sdict]; 0 <= sdict < 2^64 kept; rw_cells
   (ac_sp F + P_S_OFF) [C4 jl] -> rw_cells (ac_fr F + 240) [C4 jl]; x1 even kept; frm0 fc kept. ADDED (as the AU deflate site):
   the dlen shadow byte at 4; ShadowWrA.shw over the locals band. DROPPED: NONE.
   r2 AU code (symbol + offset; AU_A17_walk.v): `ld a1,416(s1) ; ld a1,1240(a1) ; beqz a1 ; ld s3,216(s1) ; mv a2,s3 ; jal
   inflateGetDictionary` at target_run+0x1404 .. +0x1418, return target_run+0x141c; a0 = the slot's word, a1 = sdict,
   a2 = ac_fr F + 240, sp = ac_sp F. Use as a Section Hypothesis named inflateGetDictionary_siteA_r2 :
   inflateGetDictionary_siteA_r2_stmt librep hp AI glob_shzA. STATEMENT ONLY. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState InflateApi2.
Import -(notations) ZIface DeflateState InflateState.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_igdStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Module DSt := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.

(** arm 17's dlen local: target_run's fake frame + 240 (inside the locals band [ac_fr F + 32, ac_fr F + 480)) and its
    shadow byte (shadow_of (ac_fr F) + 240 / 8). From the AU walk (         's AU_A17_walk.v au_s1a / au_s1b): the arm
    reads the dlen address from slot 216 (`ld a1,216(s1) ; sw zero,0(a1)`, then `ld s3,216(s1) ; mv a2,s3`), slot 216 =
    ac_fr F + 240, and it unpoisons the shadow byte with `li a1,4 ; sb a1,30(s7)` (s7 = shadow_of (ac_fr F)).      the
    premises and the post name these two constants only, never the decimals. *)
Definition A_IGD_DLEN_OFF : Z := 240.
Definition A_IGD_DLEN_SHB : Z := 30.

Section IgdSiteA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.

  (** the post: back at ra = x1 with a0 = rc; the relation at the same (d, s, c); the dlen word and its unpoisoned
      shadow byte; the dictionary at sc_dict's payload; everything an arm keeps outside the dlen word (du's igd_postO) *)
  Definition igd_postA (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (s : PStateA)
      (m : mem) (c : vmc) (ist : inflate_state) (sdict : Z) (jl : word) (FR : bvmap 5 word)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (ms' : machine_state) : Prop :=
    let '(rcv, dd) := InflateApi2.inflateGetDictionary_m ist in
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (fc' : bv 32) (m' : mem),
      ms' = MState.MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 x8 x9 (Z_to_bv 64 rcv) a1 a2 a3 a4 a5 a6 a7
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR (MState.ret_pc x1) fc' None m' (PropExec.seg_rom psegs)
      /\ FP.frm0 fc' /\ -2^31 <= rcv < 2^31
      /\ MemInvAc librep hp AI glob_shzA F RNG d s m' c
      /\ rw_cells psegs m' (ac_fr F + A_IGD_DLEN_OFF) [C4 (if rcv =? Z_OK then Z_to_bv 64 (zlength dd) else jl)]
      /\ rw_cells psegs m' (shadow_of (ac_fr F) + A_IGD_DLEN_SHB) [C1 (Z_to_bv 8 4)]
      /\ zlength dd <= 32768 /\ Forall (fun b => 0 <= b < 256) dd
      /\ rw_cells psegs m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_dict [C8 (Z_to_bv 64 sdict)]
      /\ Mem.bytes_at psegs m' sdict (to_bytes dd)
      /\ presFA AI F (fun a => ac_fr F + A_IGD_DLEN_OFF <= a < ac_fr F + A_IGD_DLEN_OFF + 4) m m'.

  (** THE SITE: inflateGetDictionary(strm = slot's z_stream, sc_dict, &dlen = ac_fr F + 240) from inlined arm 17 at
      sp = ac_sp F, the relation at [m] with V's cell record [c], slot [slot] a K_INF stream *)
  Definition inflateGetDictionary_siteA_r2_stmt : Prop :=
    forall (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
           (slot : N) (z : zstrm) (ist : inflate_state) (hnv sdict : Z) (jl : word)
           (x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      actx_siteA F -> fpA F RNG -> MemInvAc librep hp AI glob_shzA F RNG d s m c ->
      (slot < 16)%N -> nthN slot (DSt.d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |} ->
      rw_cells psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_dict [C8 (Z_to_bv 64 sdict)] -> 0 <= sdict < 2^64 ->
      rw_cells psegs m (ac_fr F + A_IGD_DLEN_OFF) [C4 jl] ->
      rw_cells psegs m (shadow_of (ac_fr F) + A_IGD_DLEN_SHB) [C1 (Z_to_bv 8 4)] ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw psegs m
        (ac_fr F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS_N ->
      bv_unsigned x1 mod 2 = 0 -> FP.frm0 fc ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG
        (igd_postA F RNG d s m c ist sdict jl FR x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
        (MState.MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9
                 (wz (nthN slot (pws c) 0)) (wz sdict) (wz (ac_fr F + A_IGD_DLEN_OFF)) x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_igdStmt.A_IGD) fc None m (PropExec.seg_rom psegs)).
End IgdSiteA.
