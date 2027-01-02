(*            (shared C5               , rules                ):                            ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* EDITS (         ,                   ,                ): none: the retarget_r5 output unchanged (Both route: port_r4 +            , retarget_r5 +            ). *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template                   (md5         ) with the patch list                           (5 patches). The unwinder premise of the zc UWC socket on the both image: uw_chainZA and zchainA are RE-STATED (the frame pointer at zcalloc's malloc is 1: the two-entry trace of the laid inflate_zcA, no chain, no record) and proved anew (uc_stop); uchain_len_leA, bytes_at_of_rdnA, bytes_le8_of_cellA, keep_above_of_agreeA, upw_mra_eqA are the template's; uw_record_of_lmemaA keeps its words with the both frame's save offsets 656 / 664. The header's words on the chain are the template's and STALE. *)
(* unit-d            (zc item 6, piece Z4;          ): THE CHAIN at the zc UWC socket (ZcUwcA.uwc_stmtZA's trace
   premise). At updatewindow's window ZALLOC, zcalloc ->            tail-calls malloc with updatewindow's sp (csp),
   inflate's frame pointer (s0 = sp0, inflate's entry sp) and updatewindow's ra (A_UW_RA_ZA), so the unwinder reads
   inflate's own record (the saved s0 at sp0 - 16, the saved ra at sp0 - 8, which inflate's prologue stores) and then
   the caller's chain from the caller's s0. [uw_chainZA] builds malloc's premise `aunw M ..` at the call from:
   - inflate_zcA's entry premise: the caller's chain at the entry memory m0, from (sp0, s0), at UDEPTH - 1, its trace
     with [AMALLOC_PC; UPW_MRA; ra] in front in the layout's list (UPW_MRA = A_UW_RA_ZA), and ZcHkStmtIA r3's
     `s0 <> sp0 + 8`;
   - the record at the call's memory M (bytes_at, as the uc_step constructor reads it);
   - the memory at and above sp0 kept from m0 to M (inflate writes below its entry sp, the z_stream, its blocks, the
     output and the scratch, none of them on the thread stack above sp0).
   [uchain_len_leA] bounds a walk's trace by its depth (aunw's `length tr <= 28`). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_updwinStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcHookA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcHkStmtIA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel SymEx2 SymEx2Expr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflMem6a.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).
#[local] Abbreviation uchain := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.uchain.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top.
#[local] Abbreviation al_U := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U.
#[local] Abbreviation AMALLOC_PC := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC.
#[local] Abbreviation UDEPTH := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.UDEPTH.

(** a walk's trace is no longer than its depth *)
Lemma uchain_len_leA : forall (m : mem) top pc prev frame k tr, uchain m top pc prev frame k tr -> (length tr <= k)%nat.
Proof.
  intros m top pc prev frame k tr H.
  induction H as [prev frame k Hn | prev frame k fp ra H1 H2 H3 H4 B1 B2 Hra
                 | prev frame k fp ra tr H1 H2 H3 H4 B1 B2 Hra Hfp HC IH]; cbn [length]; [lia| lia|].
  destruct (Z.eqb_spec ra pc) as [E|N]; cbv iota in IH |- *; cbn [app length]; lia.
Qed.

(** a read of n bytes is the bytes at the address (the converse of Mem.bytes_at_rdn) *)
Lemma bytes_at_of_rdnA : forall (m : mem) n a bs,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) n = Some bs -> 0 <= a -> a + Z.of_nat n <= 2 ^ 64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m a bs.
Proof.
  intros m n. induction n as [|n IH]; intros a bs H A0 AN.
  - cbn in H. injection H as <-. split; [lia|]. split; [cbn [length]; lia|]. intros i Hi; cbn [length] in Hi; lia.
  - cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn] in H.
    destruct (match m (wa a) with Some b => Some b
              | None => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.seg_rom psegs (wa a) end) as [b|] eqn:E;
      [|discriminate].
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn psegs m (wa a + 1) n) as [r|] eqn:R; [|discriminate].
    injection H as <-.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_succ in R.
    pose proof (IH (a + 1) r R ltac:(lia) ltac:(lia)) as (_ & BL & B).
    split; [lia|]. split; [cbn [length]; lia|].
    intros [|i] Hi; cbn [nth_error].
    + rewrite Z.add_0_r. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mrd,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.seg_rom in E. exact E.
    + replace (a + Z.of_nat (S i)) with (a + 1 + Z.of_nat i) by lia. apply B. cbn [length] in Hi. lia.
Qed.

(** an 8-byte cell (E1's MemRel.cell, inflate's frame form) is the word's le8 bytes *)
Lemma bytes_le8_of_cellA : forall (M : mem) a (w : word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M a 8
    (bv_unsigned w) -> 0 <= a -> a + 8 <= 2 ^ 64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M a (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.le8 w).
Proof.
  intros M a w H A0 A8. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell in H.
  rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.word_to_le_bytes_zw 8 (bv_unsigned w)) in H by lia.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw in H. rewrite Z_to_bv_bv_unsigned in H.
  apply (bytes_at_of_rdnA M 8 a); [exact H| lia| cbn; lia].
Qed.

(** inflate's record in its save area (LMEMA's iframeA: ra at sp - 8, s0 at sp - 16, the entry registers R0) *)
Lemma uw_record_of_lmemaA : forall `{rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} v w (M : mem),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v w M ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v - 16)
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.le8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_R0 v) (Z_to_bv 5 8)))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v - 8)
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.le8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_R0 v) (Z_to_bv 5 1))).
Proof.
  intros rc v w M ICX LM.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.la_fr v w M LM) as (SV & _).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_sp v ICX) as (SPL & SPH & _ & _).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_SAVE in SPL.
  split.
  - pose proof (SV 8 656 ltac:(cbn; tauto)) as C.
    replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_SAVE + 656)
      with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v - 16) in C
      by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_SAVE; lia).
    apply bytes_le8_of_cellA; [exact C| lia| lia].
  - pose proof (SV 1 664 ltac:(cbn; tauto)) as C.
    replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_SAVE + 664)
      with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v - 8) in C
      by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_SAVE; lia).
    apply bytes_le8_of_cellA; [exact C| lia| lia].
Qed.

(** input (iv) from an agree_out whose ranges all end at or below sp0: the memory at and above sp0 is kept (case W's
    composition holds `agree_out (A_infwX1.xbigA ..) m M` from A_infwX1.x_chain; at the zc call every range of it,
    inflate's frame and callees' stack up to sp0, the fake region, S, the z_stream, the output, the window and their
    shadow, lies below sp0) *)
Lemma keep_above_of_agreeA : forall (F : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges) (m M : mem) sp0 top,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out F m M -> Forall (fun r => fst r + snd r <= sp0) F ->
  0 <= sp0 -> top <= 2 ^ 64 ->
  forall a, sp0 <= a < top -> M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a).
Proof.
  intros F m M sp0 top AG FE S0 T64 a Ha.
  apply AG. rewrite wa_unsigned by lia.
  clear AG. induction FE as [|[lo n] F' H1 _ IH]; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges]; [tauto|].
  cbn [fst snd] in H1. intros [X|X]; [lia| exact (IH X)].
Qed.

(** updatewindow's [jalr a3] returns to the address inflate_zcA's trace names *)
Lemma upw_mra_eqA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHkStmtIA.UPW_MRA = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.A_UW_RA_ZA.
Proof. reflexivity. Qed.

(** THE CHAIN: malloc's unwinder premise at zcalloc's malloc inside updatewindow.
    BOTH (b3): on the both image updatewindow holds s0 = 1 at its `jalr a3` (`li s0,1` stands before it: the laid
    Both/DUA/Zi/A_updwinStmt.auwA_enter0 has x8 = 1 at strm->zalloc's entry), and zcalloc /            keep s0, so
    the unwinder's frame pointer at zcalloc's malloc is 1: it reads no frame record and the trace is the two
    entries [AMALLOC_PC; UPW_MRA] of s5's laid inflate_zcA. The ASan image's premises (the caller's chain from
    inflate's entry, inflate's record at the call's memory, the memory kept above sp0) have no both form and are
    not taken. *)
Theorem uw_chainZA : forall `{rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} (M : mem) (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout)
    (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (lo csp : Z),
  (* inflate_zcA's entry premise *)
  In [AMALLOC_PC; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHkStmtIA.UPW_MRA] (al_U L) ->
  (* the call: updatewindow's sp, below the run's top *)
  1 <= csp -> csp + 16 < al_top L -> al_top L <= 2 ^ 47 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG lo (al_top L - lo) ->
  exists tr, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aunw M L RNG lo AMALLOC_PC (wz csp) (wz 1)
               (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.A_UW_RA_ZA) tr.
Proof.
  intros rc M L RNG lo csp UIN C1 STOP T47 FSTK.
  exists (@nil Z).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aunw. left.
  rewrite !unsigned_lit by (unfold A_updwinStmt.A_UW_RA_ZA; lia).
  split; [lia|].
  split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.uc_stop; intros (X & _); lia|].
  split; [cbn [length]; lia|].
  split; [| exact FSTK].
  rewrite upw_mra_eqA in UIN. exact UIN.
Qed.

(** case W's ZCHAIN: the unwinder premise at the socket, at updatewindow's sp below inflate's frame.
    BOTH (b3): from inflate_zcA's two-entry trace and the stack bounds the composition holds; the ASan image's
    premises on ra, s0, the chain, inflate's two save slots and the memory kept from sp up are not taken. *)
Theorem zchainA : forall `{rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint)
    (M : mem) (lo : Z) (sp : word),
  1024 <= bv_unsigned sp -> al_top L <= 2 ^ 47 -> bv_unsigned sp + 16 < al_top L ->
  In [AMALLOC_PC; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHkStmtIA.UPW_MRA] (al_U L) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG lo (al_top L - lo) ->
  exists tr, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aunw M L RNG lo AMALLOC_PC
               (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA (bv_unsigned sp) - 112))
               (wz 1) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.A_UW_RA_ZA) tr.
Proof.
  intros rc L RNG M lo sp SPL T47 STOP UIN FSTK.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflMem6a.fa_ofA_bounds (bv_unsigned sp)) as (Fa1 & _).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_SAVE in Fa1.
  apply (uw_chainZA M L RNG lo _ UIN); [lia| lia| exact T47| exact FSTK].
Qed.
