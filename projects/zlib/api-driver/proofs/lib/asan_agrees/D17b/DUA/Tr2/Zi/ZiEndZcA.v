(*                               r2 port (ASan pin         ) of 11-15 D17b/DUA/Zi/ZiEndZcA.v (       , md5                                 ) by               (no change) +             ; bundle claim                 Its 2 decimals          are the fake stack length (ALayout ao_fake, AFake_iface FAKESZ), kept as in 11-15. Imports          's Zc/ZcFreeA and my Zd/ZdEndA5, ZdEndA7, Zi/A_iendF, ZiEndA2, ZiEndA3. *)
(*         (ZC on ASan, item 5's walk;           item 2): inflateEnd(strm = pv) at the zc hooks (HKA_ZC: zalloc =
   zcalloc, zfree = zcfree, no block header), the twin of pc-inflate's ZiEndA1.iend_walkA / ZiEndA2 / ZiEndA3 over the
   same machine pieces (A_iendStmt / A_iendF, generic in the hook's address), with the free through zcfree
   (ZcFreeA.ade_zcfreeA) and the z_stream in ANY block of the client list (uncompress2's is a class-2 fake frame):
   - [zshz_keepA]: a zero shadow inside a listed block rides through a call that keeps the client view (a heap block's
     shadow is pinned by the heap, a fake frame's is a client address);
   - [aie_stZ] / [aie_winZ]: the state's free / the prologue and the window's free (ZiEndA2's aie_stA / aie_winA);
   - [iend_walkZ] (statement) and [iend_walkZ_ok] (ZiEndA3's iend_walkA_ok). The walk's geometry, footprint and the
     two zero shadows are premises here; ZcIEndA derives them from the representation.
   r1 (          , as ZiEndA1-3 took it): the stack premise is lo + 64 + AFREE_STACK <= sp. NEW.
   Release path (          ,               ): the frees give AFpZone.fpk; the footprint after each comes from the
   blocks still listed (aieA_fp_fpkZ / aieA_fpz_fpkZ; a fake-frame z_stream through AMalloc_iface.AI_fakez);
   iend_walkZ gains `ab3_addr kS + 96 <= ab3_addr kS + ab3_size kS` and posts AFpZone.fpk Lay. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Monad AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA DslMonad ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ImplA ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA RtCellsHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ITreeAU2 ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA A_sitesA ASpKitE0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_hookF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require Import A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepAP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require Import A_iendStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_iendF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require Import ZdEndA1 ZdEndA2 ZdEndA4 ZdEndA5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdEndA7.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require Import ZiEndA1 ZiEndA2 ZiEndA3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcFreeA.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_ZiEndZcA () := KReplay.lz_vm "#$V_I<9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr25AsanW5ABase7alayout00C9!s|ULibA5ExecF9footprintI!snU7DslSpec6DState6dstate!taYSpec8AsanCtrl4aptrI8!t_XZlib2zt00!sf^4zobj00!v1V3DUA6ModelA7P!v4$A00I47Corelib4Init9Datatypes4list!sF?prod!sF/7Numbers7BinNums1Z00!ymo6ablock00I45stdpp9bitvector;definitions2bv00K!td=N02!sD=8positive!sKI3!v<<6option!v>@N!x4X!{?'7ZHooksD3zev00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!uPG1!xf=uni!y-$!t?9?!s<2>!tO$!sE+=machine_!}E'!y7b2Zi:A_iendStmt8aieA_geoC;!s}a8ArmStmtA8ab3_addr!twq7!tw$fpC!|-h=AMalloc_iface5AHEAPC!~~`5psa_mC!xr;3app!sC,5Lists7ListDef3map!wEl9to_!~U%!wFdSp7LibRepA8lbl_relAC!#9Mc8d_!tl$s!|=25Logic2eq!{Hf!u/,5bmapAK!#3zB1!xjWLib3Mem7mem_invC:!u+]5DAImg5psegs!tYZ5Frame3st!xfd3D6A8RtCellsA9rt_c!s0$C56Stdlib6ZArith6BinInt1Z2le!sB<3add!uGZ8RunConst4ATOP!#:==Z02C!#;{m;AFREE_STACK!s~o6al_top!#Cg`3rng!w3=subC4!sC&!#3i$4List2InK!#@B@!v_p8!v_%PC!#8Op9A_IE_RA_W!uCB1!uCo4al_U!swo7ab!#;dg!sz3siz!}==6modulo!|S@1!#6unlremA!#?9p!uW$!#3QX4Step8rw!#4x$!#Awt_strm!#:n73and00!#69=t!~+=powI!#8ZYCells4cell00K!sje1C!#J^?7Z_to_bv!t8f2!yJc7ShadowA4shz!#GQq7IE_HEAD!s|uSYNC!#>5_5munch!#5n<prod!#@s[!t1&wmono!urq:!#IJ$rame!#5eh7AFpZone3fpkI!#W]Y5Stdio9stdout_s!#Z2X3!#J7+6psa_so!uWi!#K~0:aheap_pres!t,w3aci!#D{f5ImplA7implMD!#Ja^!#To&7replayD!w_a8am!uc$!smb6afreeD!#M0d9s!#M1&!vAf:blk_remov!#;{Z6M!td$2MS!#KX`mkR!#D7yS!#8{b5RTlsA6RATP_A!#9pj3SHB!srk9s!s-$_of!#QyC2!#M}ZPropExec7seg_rom!u2dLayoutA:HIGHMEM_LO!syk8amem_rng!#V:8or!#@|W!#aU73!zrq4A_IEC!u+75proj1!sA83notC!#akX5wview!#W|]2wa!#Z?9x!#;WX!s~&3mr!#Ugc7ATOP_lo!snihi!xYf7ZiEndA28aie_rasA!#Mce8!#Mc%P8bmapA_In!twed7ZdEndA5<In_LBL_heapA!s~m2<ablk3_fact!u{e!#T70blkC!#CZY9AsanEmbed4shad!sme5shlen!uVo=!#f3$_!#8@$!zQf8!zQ$ZcA7In_LOFK!#DQv?AI!#@B$_bounds!v0o7AIMG_HI!|Yf9A_z!u+$A>!#E\%_prefix!~Yg!#84$F>aieA_enterW_ok!#U-;>pow_pos_nonne!#:i84True!#V6=:pow!sf&K!#je:!#t><:comparison!t2>7!sL%eI!#b0&9micromega:ZM!s1';!s\%!vY$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula05!sh6=Ring!t]+7!sQ'0C!su;5eKind!t<<4kind01!t\F4K!t\L!su77EnvRing5PExpr!sI8!st13Op205!#U;<unit!t8G7!v9<8B!u#&C!xb@CZ!sT$Checker_sound!#{C<bool!$#E-!sF81!t@A=!t@0C!y^<4fin!#8+V6Common7RunDraw:atop_range!t:69SatDivModCZ_mod!}?&!s,&!|^=div_mod!#a#<mul!sC=div!sC<=mod_pos!#7'$!sMAneg!sM25!uL$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!#4s<!#\dZ9LiaTuning9zify_doneK!y;@!#49/2!|]D5Psatz06!sOK2!{%<3nat!sEC1!u2N1!#6E?3!sD@2!#4gE8!sJF3!#3ND2!#4`H!spF3!t_F6!#C;V!$:x,evtF!y[$!#A=v8AI!#cM$!xs,!$'i06Forall!#vgj!tL1=aclient!#4`&!zF;fst!sC=sndK!#S\:1!u+wA!u+'ap!#6j&!#Hec6ASHOFFK!#E\m!$;J&1!s{rkind!}dH7!|uI!#>7E5!sIE4!#Ee75False!#=[-!{D9!#y9dZc7ZcFreeA;ade_zcfreeA!s}n8A_ZCFREE!#76M3!#8qJ4!w#>3Pol01!#|p?3!#[L78eq_ind_r!#w'@;bv_unsigned!#fp`<!sm'_lit!uqK5!sOK7!#VkmB!#}i&_pres_blk!$3l<6of_nat!#iBZCells:!t;%sizeC=!#PGc!#TO'4Walk:zshz_keepA!#:@{akez!#Z2oscl!$-Gql!tt$!v|t<!$D+%_fpkZ!#UKm;!s~$zfw_ok!}+a6ret_pc!ska;!sk%_even".
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top.
#[local] Abbreviation al_U := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U.
#[local] Abbreviation AFREE_PC := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC.
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA.
#[local] Abbreviation ab_addr := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr.
#[local] Abbreviation ab_size := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size.
Local Notation wz z := (Z_to_bv 64 z).

(** a block of [map to_ablock LO ++ FK] stays one of the heap list whatever the library's part *)
Lemma In_LOFK : forall (LO X : list ablk3) (FK : list ablock) b,
  In b (map to_ablock LO ++ FK) -> In b (map to_ablock (LO ++ X) ++ FK).
Proof.
  intros LO X FK b H. apply in_app_or in H as [H|H].
  - apply in_or_app; left. rewrite map_app. apply in_or_app; left. exact H.
  - apply in_or_app; right. exact H.
Qed.

Section Walk.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  #[local] Abbreviation replay := (ZHooksD.replayD (amallocD RESV) afreeD).
  #[local] Abbreviation apres := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aheap_pres CI).
  #[local] Abbreviation aclient := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI).

  (** a zero shadow inside a block listed before and after a call that keeps the client view *)
  Lemma zshz_keepA : forall L RNG st L' RNG' st' (LB LB' : list ablock) SP (m m' : mem) (bzb : ablock) P len,
    AHEAPa L RNG st LB m -> AHEAPa L' RNG' st' LB' m' -> In bzb LB -> In bzb LB' -> apres LB' SP m m' ->
    ab_addr bzb <= P -> P + len <= ab_addr bzb + ab_size bzb -> 0 <= P -> 0 < len ->
    shz0 psegs m P len -> shz0 psegs m' P len.
  Proof.
    intros L RNG st L' RNG' st' LB LB' SP m m' bzb P len HA HA' IN IN' KP B1 B2 P0 L0 SZ.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ASpKitE0.shz0_keepA m m' P len SZ P0 L0).
    intros a' Ha'.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA' IN') as (BB0 & _ & BBT).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BB0.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    destruct bzb as [[p|cl] A n]; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr
                                       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in *.
    - destruct (A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p A n a' HA IN HA' IN' ltac:(lia)) as [E W].
      apply A_zallocA.rd_keep_eq; [exact E| intros _; exact W].
    - destruct (KP (shadow_of a')) as [E W].
      + unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
      + right; right; right. exists a'. split.
        * right; right. exists cl, A, n. split; [exact IN'| lia].
        * symmetry. apply A_sitesA.shad_shadow_of.
      + apply A_zallocA.rd_keep_eq; assumption.
  Qed.

  (** release path (              ): aieA_fp across a free (fpk) at HKA_ZC. The image and the frame by numbers; the
      z_stream's fields (a heap block or a fake frame, ZdEndA2.blk_rng_fpkA) and the state's first 96 bytes (zlib 1.4: the window pointer is at S + 88)
      (ZdEndA2.ablk3_rngA) from the heap at the new footprint; SCF is AMalloc_iface.AI_fakez (the fake region clear
      of the shadow gap) *)
  Lemma aieA_fp_fpkZ : forall Lay RNG RNG' st (LO LBL : list ablk3) (FK : list ablock) (m : mem) (bzb : ablock)
      (kS : ablk3) sp pv,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk Lay RNG RNG' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.sclr (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake Lay) 11571200 ->
    AHEAPa Lay RNG' st (map to_ablock (LO ++ LBL) ++ FK) m -> In bzb (map to_ablock LO ++ FK) -> In kS LBL ->
    ab_addr bzb <= pv -> pv + 112 <= ab_addr bzb + ab_size bzb ->
    ab3_addr kS + 96 <= ab3_addr kS + ab3_size kS -> HIGHMEM_LO <= sp - 64 ->
    aieA_fp RNG sp pv (ab3_addr kS) -> aieA_fp RNG' sp pv (ab3_addr kS).
  Proof.
    intros Lay RNG RNG' st LO LBL FK m bzb kS sp pv K SCF HA IZ IS Z1 Z2 S1 SPL (F1 & F2 & F3 & F4 & F5 & F6).
    destruct (blk_rng_fpkA AI Lay RNG RNG' st _ m bzb (pv + 56) 32 4 K SCF HA (In_LOFK LO LBL FK bzb IZ)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
                      Z.div_mod_to_equations; lia)
                F3 F4) as (R3 & R4).
    destruct (ablk3_rngA AI Lay RNG' st _ m kS (ab3_addr kS) 96 12 HA (In_LBL_heapA LO LBL FK kS IS)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
                      Z.div_mod_to_equations; lia)) as (R5 & R6).
    refine (conj _ (conj _ (conj R3 (conj R4 (conj R5 R6))))).
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.rng_fpk; [exact K| exact F1|].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.zapart_img.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI. lia.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.rng_fpk; [exact K| exact F2|].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.zapart_hm. unfold HIGHMEM_LO in SPL. lia.
  Qed.

  (** release path (              ): after the state's free, A_iendStmt.aieA_fpz from the z_stream's block alone *)
  Lemma aieA_fpz_fpkZ : forall Lay RNG RNG' st LB (m : mem) (bzb : ablock) sp pv S,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk Lay RNG RNG' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.sclr (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake Lay) 11571200 ->
    AHEAPa Lay RNG' st LB m -> In bzb LB ->
    ab_addr bzb <= pv -> pv + 112 <= ab_addr bzb + ab_size bzb -> HIGHMEM_LO <= sp - 64 ->
    aieA_fp RNG sp pv S -> aieA_fpz RNG' sp pv.
  Proof.
    intros Lay RNG RNG' st LB m bzb sp pv S K SCF HA IZ Z1 Z2 SPL (F1 & F2 & F3 & F4 & _).
    destruct (blk_rng_fpkA AI Lay RNG RNG' st LB m bzb (pv + 56) 32 4 K SCF HA IZ
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
                      Z.div_mod_to_equations; lia)
                F3 F4) as (R3 & R4).
    refine (conj _ (conj _ (conj R3 R4))).
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.rng_fpk; [exact K| exact F1|].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.zapart_img.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI. lia.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.rng_fpk; [exact K| exact F2|].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.zapart_hm. unfold HIGHMEM_LO in SPL. lia.
  Qed.

  (** at zcfree's entry for the state: the free, back at A_IE_RA_S (ZiEndA2.aie_stA at HKA_ZC) *)
  Lemma aie_stZ : forall (Lay : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout) (RNG : footprint) (d : DS)
      (st : PStateA) (LO LBL : list ablk3) (FK : list ablock) (m : mem) (sp lo pv opq : Z) (b : N) (blk : ablk3)
      (y3 y5 y6 y7 y12 y13 y14 y15 y16 y17 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word) (FR : bvmap 5 word) (fc : bv 32)
      (Q : unit * DS -> PStateA -> footprint -> machine_state -> Prop),
    AHEAPa Lay RNG (psa_m st) (map to_ablock (LO ++ LBL) ++ FK) m -> lbl_relA (d_blocks d) LBL ->
    bmapA (d_blocks d) LBL b = Some blk ->
    mem_inv psegs m -> stk psegs m lo (sp - 64) -> ATOP + 4096 <= lo -> lo + 64 + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_STACK <= sp -> sp mod 16 = 0 ->
    sp <= al_top Lay -> 0 < pv -> pv + 112 <= lo ->
    rng RNG lo (al_top Lay - lo) -> In [AFREE_PC; A_IE_RA_S] (al_U Lay) ->
    (forall (RNG' : footprint) (st' : PStateA) (m' : mem)
            (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk Lay RNG RNG' ->   (* release path: afree_post's *)
       AHEAPa Lay RNG' (psa_m st') (map to_ablock (LO ++ lremA b (d_blocks d) LBL) ++ FK) m' -> psa_so st' = psa_so st ->
       mem_inv psegs m' -> stk psegs m' lo (sp - 64) ->
       apres (map to_ablock (LO ++ lremA b (d_blocks d) LBL) ++ FK) (sp - 64) m m' ->
       implMDA RNG' (replay [] (sd_blocks d (blk_remove b (d_blocks d)))) st' Q
         (MS (mkR (wz A_IE_RA_S) (wz (sp - 64)) y3 (wz RATP_A) t0' t1' t2' (wz (pv + 56)) (wz (pv + 72))
                  a0' a1' a2' a3' a4' a5' a6' a7'
                  (wz (pv + 80)) (wz SHB) (wz (shadow_of (pv + 56))) (wz (shadow_of (pv + 72))) y22 y23 y24 y25 y26 y27
                  t3' t4' t5' t6')
             FR (wz A_IE_RA_S) fc None m' (seg_rom psegs))) ->
    implMDA RNG (replay [ZF b] d) st Q
      (MS (mkR (wz A_IE_RA_S) (wz (sp - 64)) y3 (wz RATP_A) y5 y6 y7 (wz (pv + 56)) (wz (pv + 72))
               (wz opq) (wz (ab3_addr blk)) y12 y13 y14 y15 y16 y17
               (wz (pv + 80)) (wz SHB) (wz (shadow_of (pv + 56))) (wz (shadow_of (pv + 72))) y22 y23 y24 y25 y26 y27
               y28 y29 y30 y31)
          FR (wz AddrA.f_zcfree) fc None m (seg_rom psegs)).
  Proof.
    intros Lay RNG d st LO LBL FK m sp lo pv opq b blk
      y3 y5 y6 y7 y12 y13 y14 y15 y16 y17 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 FR fc Q
      HA LR BM MI ST LOA LOS SP16 STOP PV0 PVL FSTK U2 K.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_STACK in LOS.
    pose proof (proj1 ST) as LO0.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof aie_rasA as (_ & _ & _ & RS1 & RS2 & RS3).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HA)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    change (wz AddrA.f_zcfree) with (wz ZcFreeA.A_ZCFREE).
    eapply (ZcFreeA.ade_zcfreeA AI RESV Lay RNG d st LO LBL FK m);
      [exact HA| exact LR| exact BM| exact MI| exact ST| lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_STACK; lia
      | Z.div_mod_to_equations; lia| lia
      | rewrite unsigned_lit by lia; exact U2| rewrite !unsigned_lit by lia; lia| rewrite unsigned_lit by lia; lia
      | rewrite unsigned_lit by lia; exact RS3| exact FSTK| ].
    intros RNG' st' m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' LE HA' SOE MI' ST' KP.
    rewrite ret_pc_even by lia.
    exact (K RNG' st' m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' LE HA' SOE MI' ST' KP).
  Qed.

  (** inflateEnd's entry with a window: the prologue and the window's free, to the state's zcfree entry
      (ZiEndA2.aie_winA at HKA_ZC; the continuation also gets the z_stream's shadow back) *)
  Lemma aie_winZ : forall (Lay : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout) (RNG : footprint) (d : DS)
      (st : PStateA) (LO LBL : list ablk3) (FK : list ablock) (m : mem) (sp lo pv opq mode : Z) (b : N) (blk kS : ablk3)
      (bzb : ablock) (rest : list zev)
      (x1 x3 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FR : bvmap 5 word) (fc : bv 32) (Q : unit * DS -> PStateA -> footprint -> machine_state -> Prop),
    aieA_geo sp lo pv (ab3_addr kS) -> aieA_fp RNG sp pv (ab3_addr kS) ->
    AHEAPa Lay RNG (psa_m st) (map to_ablock (LO ++ LBL) ++ FK) m -> lbl_relA (d_blocks d) LBL ->
    bmapA (d_blocks d) LBL b = Some blk ->
    mem_inv psegs m -> stk psegs m lo sp -> rt_cellsA m ->
    ATOP + 4096 <= lo -> lo + 64 + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_STACK <= sp -> sp <= al_top Lay -> pv + 112 <= lo ->
    rng RNG lo (al_top Lay - lo) -> In [AFREE_PC; A_IE_RA_W] (al_U Lay) ->
    In bzb (map to_ablock LO ++ FK) -> ab_addr bzb <= pv -> pv + 112 <= ab_addr bzb + ab_size bzb -> pv mod 8 = 0 ->
    (* release path: the state stays listed across the window's free, so its footprint comes back there *)
    In kS (lremA b (d_blocks d) LBL) -> ab3_addr kS + 96 <= ab3_addr kS + ab3_size kS ->
    rw_cells psegs m (pv + 56) (aie_strm (ab3_addr kS) AddrA.f_zcalloc AddrA.f_zcfree opq) ->
    0 <= opq < 2 ^ 64 ->
    rw_cells psegs m (ab3_addr kS) [C8 (wz pv); C4 (wz mode)] ->
    rw_cells psegs m (ab3_addr kS + 88) [C8 (wz (ab3_addr blk))] ->
    shz0 psegs m (pv + 56) 32 -> shz0 psegs m (ab3_addr kS) 96 -> IE_HEAD <= mode <= IE_SYNC ->
    (forall (RNG' : footprint) (st' : PStateA) (m1 m' : mem) (t0' t1' t2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       munch [(sp - 64, sp)] m m1 -> wmono psegs m m1 -> aieA_frame sp m1 x1 x8 x9 x18 x19 x20 x21 x22 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk Lay RNG RNG' ->   (* release path: afree_post's *)
       AHEAPa Lay RNG' (psa_m st') (map to_ablock (LO ++ lremA b (d_blocks d) LBL) ++ FK) m' -> psa_so st' = psa_so st ->
       mem_inv psegs m' -> stk psegs m' lo (sp - 64) ->
       apres (map to_ablock (LO ++ lremA b (d_blocks d) LBL) ++ FK) (sp - 64) m1 m' ->
       shz0 psegs m' (pv + 56) 32 ->
       implMDA RNG' (replay rest (sd_blocks d (blk_remove b (d_blocks d)))) st' Q
         (MS (mkR (wz A_IE_RA_S) (wz (sp - 64)) x3 (wz RATP_A) t0' t1' t2' (wz (pv + 56)) (wz (pv + 72))
                  (wz opq) (wz (ab3_addr kS)) (wz AddrA.f_zcfree) a3' a4' a5' a6' a7'
                  (wz (pv + 80)) (wz SHB) (wz (shadow_of (pv + 56))) (wz (shadow_of (pv + 72))) (wz pv)
                  x23 x24 x25 x26 x27 t3' t4' t5' t6')
             FR (wz AddrA.f_zcfree) fc None m' (seg_rom psegs))) ->
    implMDA RNG (replay (ZF b :: rest) d) st Q
      (MS (mkR x1 (wz sp) x3 (wz RATP_A) x5 x6 x7 x8 x9 (wz pv) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (wz A_IE) fc None m (seg_rom psegs)).
  Proof.
    ltac2:(KReplay.run1z (kr_t_ZiEndZcA ()) [] "#0rxp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3p'4p'5g0000g001FS10g002Ng003YS11g004_S12g005_S13O3S14g006aS15g007iS16g008IS17Q17Q!sY$8iS18O2Q18O2S19O1S1:Q1:Q!sQ$9GS1;O1g00:\S1<g00;?S1=g00;]S1>Q!s%1g00<BS1?O1O1S1@O1S1AO1S1BO1S1CO1S1DO1S1EO1S1Fg00<gS1GQ1<Q1=Q1A!s\%HO1S1IpB1000S1JQ18!s%/g00=IQ19!s%$;!tr%=gS1KO1Q1F!s%tg00?0Q!uf$?\S1L!u]$!uU&M!tA$O2!u6'CO1O1Q17g00@AS1NQ14O2S1OQ15Q!wo$@aS1Pp-0!uR%!s+5g00AhS1QfXfWfVg00C?S1RfQO1O4g00DQS1Sf`fYfWQ1RfR!s=&EgS1Tp,2rcp,2AIfbfag00GAS1Uf_!x$$HES1VQ1;g00HbS1W!vZ%g00I>S1XQ1VQ19f^f]O3O4f\O3f[O7g00JQg00KeS1YQ11Q12Q13faO4f^O2g00M0S1ZQ1GQ19!t3$MJQ!sO/bO4f_fWO3g00N[S1[Q19fVO2!s7$O=S1\g00P@S1]!sv&QHS1^Q1]f_f]f^!uP$RIS1_f`!t,$S`S1`g00T<S1ag00TYS1b!ul$!sE$U^S1cQ!zN4Q1DO1!s$,S1dO1S1eO2S1ff_O2Q1`Q1aQ1af`Q1c!sT$S1g!t^$V<S1hO2fa!sL$fbg00WTS1ifjO1!s_'faQ!tD3L!s%$!y8&j!tE'k!s,%lO2fb!t+$XgS1mfkfcg00YiS1nQ1iflO1fc!vA&ZFS1oQ16Q18!uW$Z]S1p!{f%[=S1qQ!s4'\RS1rg00]jS1s!sT$O3!sh$^JS1tfmO1O3Q1oQ1;f^!xY$;Q!xp'Q1XfjO4fhO3O3Q!v}$_[S1uf_O1fe!u[+fQ1lO2!vF$u!wT&`oS1vf`O1O2O2Q1Z!tY%bCS1wfg!v2$!~U$x!ub$bcS1y!tS&9!uh$cAS1zfe!yG0pO4fm!tW&!t:$RfdO1Q!xD6!v~,{O1S1|O1S1}!w0'~!tx&!sd$g00dRS20fd!tx%g00edS21Q1]fmQ1afj!t-$kO1S2!sE%fiS23Q1Rfe!tJ9!xY5!s85MO1S24O1S25!z;/!zC+26!s517!y[6!sJ38fiO4!{{$h@S29!vB$yfj!u&$h[S2:fjg00i7S2;!st'!vB%2<Q1gO2S2=!wq$!ur%oQ1RfgO1Q1pg00iTS2>g00jXS2?g00k\S2@Q1EflO2!sJ$Q!sE$lBS2AQ!s@%j!s@%sQ2>!z-%O4!t%&p!wD&h!v^2!v/%B!tb%CO1S2DO2!t&%Q2?!s}%Q1Rfi!wp$!t&/4g00mFS2EQ1]fqQ1afnQ2!z5$cQ1!sp$FO4Q!sE%rQ1RfjO1Q1~O4Q!vF$g00nSfn!}|%ng00oi!zs%0Q15Q1J!s%$!#8WF11?S2G!}-$7!#:&$O2S2Hg012BS2I!#:@&np+01D!w;&J!s3$O4!uE$HO1S2KO3p+01Ef=O3g012bS2LQ1]p+01Ff>!s:$3eS2M!s7%?f{fvfufmflfkfjfiO:g015>S2N!#8@$+01Op+01NfBO4Q!#8V-p+01PfCQ1UfBO1!~X5!#8E$p+01LQ1zp+01C!}F/!s{$O4p+01K!xO%p+01JO3f@O7Q1Zg016PS2Og017ZS2PfCO1Q2P!s]%1O3Q1\Q1]fBO2S2QQ!#8$$C!si$!vA&K!vA$O4g018_S2R!u0$g01:>!u:,O2S2S!u1?P!u1&G!u13R!t~%O!u1,NO3!tH&L!tH$fEfDO6!yN&EQ1a!tc%22O2S2TQ2F!ti$;VS2UQ1OfIg01<hS2V!yL$!t8&g01>3!t}&4RESVO2S2Wg01?:S2X!#:<%p+01Eg01@?S2!ts1Tg01AKS2ZQ1!sL$I!u<3TO4O3O5O8fHfeg01BYS2[g01CZS2\!|B%g01D[S2]O2S2^!|U'!u]$N!w#%2p!xI$!sS'F3O2S2_fEfDf!s<&!ur&L!ur&`O2!s>2!#4M/LQ1@O1S2aO1S2b!#4N&cO2S2d!s`'!vi$O2S2e!~7+!wl$O1!t&+2!|L$ffBfAf@f?f>!tB?>!#6S%g!#5g+h!#4}$!uL&G@O2S2i!s6+HLS2jQ2`!t?/jQ2d!s6,!t4$O2fpfofn!|n$=f<f;f:OOfgQ2fffg01I^S2kQ1FO1S2lfFg01J@S2mQ1]O1O7O6!#CO:!s+Gi203t6'pB1120i213t5!s3%1i223t4!s3%2i233t3!s3%3i243a7!s3%4i253a!sg&5i263a!sg&6i273a!sg&7i283a!sg&8i293t2!s3%9i2:3t1!s3%:i2;3t0!s3%;i2<2m!s2%<i2=2m1!s2$=i2>3st!s?%>i2?4RNG!s4%?fKQ1Qftfs!#7&$mO1!#7#&Q1aft!}%%uO2!s:$ZQ18Q1wfu!xU$BO1S2nO2Q1yO3!sZ%fuQ2;Q2<!sF$LQ25O1S2oO1S2pO2S2q!sn&`g01KHS2rQ1nfu!{V&Q29Q2:Q1yfs!t=2sQ1x!t5,g01L[S2sfs!#@n$!s8$MlS2t!u'&!s>%ft!#91$ufs!t+0Q1Rfn!yf%!t1,!s;&!t60Q2s!s=+~!sg&t!#@s+!s>'S2u!t9+!t&+!sU1fsQ!#;|$!tH'1`Q2u!s?&2O2!sV'1`!#@IB!s%/L!s+'!s%%}!#?_-!s$=S2v!ux1`Q2v!w8$!s0%t!t]%!s$;Q!#6T$}Q!#6O0Q2WQ!#67'Q1pQ1Kg01NFS2wfqO1fmO3f|O8f{fNQ2[Q2\fl!#?x%vO2fkQ2_fjfifhfgff!s?&tO2fefdfcfbfaf`f_f^f]f\f[fZfY!#N$$fUfTfSfRfQOOfP!#3K'OOO2S2xfOQ2lfwQ!~V-f0!wW&v!{>%w!z#2xQ!{63xQ!zs,Q!zn%x!zn4v!sm2v!y^3fv!zi'!y&,!s9%!tQ$1`fxfvO!zd3q!zd7q!zd9q!zd:!s>'S2y!t9+!t&+!t`4!zd'q!zd+y!s?&!zd1!yZ%q!yZ1v!yZ+wO2S2zO!y]@!vM-y!w<4y!w<5y!w<4!x'3w!w<4w!w<5!s9%f!sO$`f!sk$!w<2r!w<7r!w<9r!w<:!s>'S2{!t9+!t&+!t`4!w<'r!w<+{!s?&!w<7!tn+2z!w5&xO!w0@UQ!#EA$B!}jEQ2wfuO1fq!#Fk$AO8p+01@fR!}k&p!}R&zO2foQ2_!#<p%kfj!s?&xO2!}}'!}sEOOfTQ2xfSQ2lf{!}^3!xE'{!y44|!y45|!y44z!y42z!y44z!y45!s9%f{!wy%|fzO!y43u!y47u!y49u!y4:!s>'S2|!t9+!t&+!t`4!y4'u!y4+|!s?&!y47u!}J1z!}J+{O2S2}O!y>>!vz$}!vz5}!vz4{!vz2{!vz4{!vz5!s9%f|!ug%}f{O!vz3v!vz7v!vz9v!vz:!s>'S2~!t9+!t&+!t`4!vz'v!vz+~!s?&!vz7!tn+2}!vs&|O!vn>!}-'F!}-IyO1fu!#Ps%!}-%DfV!}-&t!|m&~O2fsQ2_frfq!#G$$!s?&|O2!#Pz+!}6COOfXQ2xfWQ2l!~>$!#;i3!s<&!xx2!~q$!x{4~!x{2~!x{4~!x{5!s9%!t5$!w?$!t%$f~O!y%3y!y%7y!y%9y!y%:!s>'S30!t?2!t0+!tl4!y/'y!y/'30!s?&!y/7y!}'1~!}''!t=&S31!y<=!v}1B!v}3!u$'!uy-!wc%!uw2!s;&!w-2!s<,!uf$!up+B!s}&!w42z!w47z!w49z!w4:!s>'S3!tB3!t0+!tr7!w7'z!w7+2!sB,!w:7!tz+31!w3,A!w-=!}D'J!}DI}O1fy!}D%I!}D%HfZ!}D&x!#Q@+CO2fwQ2_fvfu!#M[%!sB+AO2!}\'!}REOOf\Q2xf[!}J&D!#F542rQ2J!y12C!y15C!y17C!y18C!y1+D!wm+!uM'!y12}!y17}!y19}!y1:!s>'S33!tB2!t0+!tr7!y1'}!y1+3!sB,!y17}!}E0!vE'!s3+DO2S34!y>;!v{-D!v{5D!v{7D!v{8D!v{+E!u_+F!s}&!v{2~!v{7~!v{9~!v{:!s>'S35!tB2!t0+!tr7!v{'~!v{+5!sB,!v{7!tz+34!vq,E!vl;!}+'N!}+Hp+01BO1f}!}/%M!}/%Lf^!}/&|!|k,GO2f{Q2_fzfyfxfwfv!sB,EO2!}D'!}7EOOf`Q2xf_!}/&H!}/2!x|+F!x|5G!x|7G!x|8G!x|+H!w`+I!u?&!x|1!u{&!y#4!s>&!y&6!s@+!y,5!sA/S36!tN2!t</!u%7!y3&!t`,1`Q36!sE,!y66!u41!y6'G!}6/HO2S37!yF9!v~1H!v~7H!v~8H!v~+I!uV+J!t<&!v~5C!v~:C!v~<C!v~=!sA'S38!tN2!t</!u%7!v~-C!v~+8!sE,!v~:!u4+37!vt,I!vo9!}7'R!}7LF!#ip$B!}:%Q!}:%Pfb!}:%p+01AQ2ep!#=0$_f~f}f|f{fz!}6,IO2!}K'!}>EOOfdQ2xfc!}6&L!#On9!vo&!x~5K!x~8K!x~+L!wV+M!s?$!x~7F!x~:F!x~<F!x~=!sA'S39!tN2!t</!u%7!x~-F!x~+9Q2T!xt7F!|t4K!|t/LO2S3:!y%7!vW'L!vW8L!vW+M!u/+N!sw&!vW5G!vW:G!vW<G!vW=!sA'S3;!tN2!t</!u%7!vW-G!vW+;Q2`!vW7!u&+3:!vM,MO!|K>V!|KLJ!|K%F!|K%U!|K%Tff!|K,E!|6,O!#BZ%Q2_p+01Cp!#Hh&Ap+01@f~!sQ,MO2!|v'!|iEOOfhQ2xfg!|a&P!#:q2!xm$N!xm8O!xm+P!wE+Q!t{&!xm5J!xm:J!xm<J!xm=!sA'S3<!tN2!t</!u%7!xm-J!xm+<!sE,!{a-!xw/J!|P4O!|P/PO2S3=O!|N7!tL-P!vO+Q!u#+R!se&!vO5K!vO:K!vO<K!vO=!sA'S3>!tN2!t</!u%7!vO-K!vO+>!sE,!vO:!u4+3=!vE,QO!|F<Z!|FLN!|F%J!|F%Y!|F%Xfj!|F,I!{s,S!#B#%!|F&Gp!#H$&!sD$Dp+!#{~'!tn&p!|g3!|ZEOOflQ2xfk!|R&T!|R3!vn-R!xq+S!wI+T!s?$!xq7N!xq:N!xq<N!xq=!sA'S3?!tD$!tN+U!t</!xq5S!xq/N!xq+?!sE,!xq:N!|B4S!|B/TO2S3@O!|@5!uw-O!uw:O!uw<O!uw=!sA'S3!xJ$U!uw+V!t</!uw5T!uw/O!uw+A!sE,!uw:!u4+3@!um,UO!{h:^!{hLR!{h%N!{h%]!{h%\fn!{h,M!{:,W!#@i%!{h&Kp!#Fl&Ip+01Hp!#Hm$!sT'U!sT%!|13p!{|MOOfpQ2xfo!{t&X!#M;6!v?&Q!xM:R!xM<R!xM=!sA'S3!tx$X!xM+Y!sG,!xM7W!xM/R!xM+B!sE,!xM:R!{F4W!{F/XO2S3C!xZ1!u`4S!u`<S!u`=!sA'S3!wd$Y!u`+Z!sG,!u`7X!u`/S!u`+D!sE,!u`:S!{/+C!uV,Y!{,9b!{,LV!{,%R!{,%a!{,%`fr!{,,Q!zW,[!#?P%!{,&!#V$$p!#Hx&Lp!#G;$!sT'Y!sT%!{N3p!{AYOOftQ2xfs!{9&\!#K>9!vL&U!xB<V!xB=!sA'S3!tj$\!xB+]!sG,!xB7[!xB/V!xB+E!sE,!xB:V!z|4[!z|/\O2S3F!zz1!u>+W!u>=!sA'S3!w4$]!u>+^!sG,!u>7\!u>/W!u>+G!sE,!u>:W!zZ+F!u4,]!zX7f!zXLZ!zX%V!zX%e!zX%dfv!zX,U!z&,_!z&%T!zX&Sp!#C\&Qp+01Pp!#E-$!sT']!sT%!zy3p!zleOOfxQ2xfw!zd&`!#IA3!vP&Y!x+=Z!x++!tQ$`!x++!sG-!x+7_!x+/Z!x++H!sE,!x+:Z!zD4_!zD/`O2S3I!zB0!u#1[!u#+!v\$a!u#+b!sG,!u#7`!u#/[!u#+J!sE,!u#:[!z,+I!tu,a!z'5j!z'L^!z'%Z!z'%i!z'%hfz!z',Y!yU,c!yU%X!z'&Wp+01Vp+01Up!#Dx&S!sT,a!sT%!zL3p!z?qOOf|Q2xf{!z7&d!#F~9!v`&]!wy&p!uE%!wv&d!sD,!wv7c!wv/^!wv'!sz+^!{9'!sT+!x,:^!z-4c!z-/dO2S3K!z+5!uM&!tQ,_!tQ4_!tQ1d!tQ<_!yX+K!tG,e!yV3n!yVLb!yV%^!yV%m!yV%lf~!yV,]!y$,g!w>%\!yV&[p+01Zp+01Yp+01Xp!#A#$!sT'e!sT%!yw3p!yjwO!si$AQ2xp!#af$!yb$h!#Mb=f!wW/a!wW4a!wW1f!wW<b!y&4g!y&/hO2S3L!s_7c!x8+L!sU,i!x6022!x6Lf!x6%b!x6$21!x6$20!v?$!x9,a!wc,k!wc%`!x9&!s'$^p+0!$V#$!sT$[!sT,i!sT%!xZ3p!xMw!x9%E!x9&D!x9&l!#zE5!vh'e!wI4k!wI/lO2S3M!w2&M!s>,m!w0/6!w0Lj!w0%f!w0%5!w0%4!u6$!w0,e!vZ,o!vZ%d!w0&cp+01bp+0!#8z%p!#;$$!sT'm!sT%!wQ3p!wDw!w0%I!w0&H!w0%20!w07p+01n!vs-20O2g01Pb!|C$y!z2%2S3N!wM%!zz&=O2Q18!s9-f0O2Q2:f0p+023!{|&g01Q=S3OQ1ZQ1Ig01QV!$]F$25g01RSS3Pf1O1O3Q2kQ1HO1O3O1g01SQS3QQ1H!s%$!sa&Sk!sa&6Q3Pf2!$[n$[Q1Hf0O2O3i2@1bpB012@O2O2!$S-&A1apB112A!wC%CO3Q3Ng01Tj!xo+!$L_O!s%AL!s%:!sA>!s%/jO1S3RO1O1S3S!$MM53T!s1,U!sF5!s$KS3VQ!$of'O2S3Wg01V2!v//!sD'!v9~!v9&LQ3TO1S3X!u-E!s$AS3YO2S3Zg01W:Q29!#3<%1eQ1rO2S3[Q2:Q1r!$Ur+3SO1S3\O2S3]O2S3^O2S3_!s]$!#Nv'rQ2<O2S3`Q1yO3S3aQ29Q!{6&8Q1rQ1qO3O1S3b!t@02]!{s$Q2]Q3]O2O2S3c!t#02]!t#$!s|&d!sy,2]!sy+eO2S3fO2S3gO2S3hO2S3i!#5B%_Q3i!#58+>!#58J22!#58$n!#58$=!#58$<p!#KQ$!#58&m!#4b'27!|E%l!#58%kp+01jp+01ip+01hp+01g!sT,5!sT%fp+01ep+01dp!#5m:p!#5`b!#58$Q!#58%P!#58%8!#581!vG&9Q3aQ3h!vP,B!vPL6!vP$22!vP%!$KT$2@!tV$!vP+21!uz,;!uz$20!vP&op+0!$<E$mp+01lp+01k!sT,9!vP%!vq3p!vdw!vP%U!vP&T!vP&<!vP3!vG%9Q3bQ3g!vP,F!vPL:!vP%6!vP%!$Dv$2D!tV$!vP,5!uz,?!vP%4!vP%2!s\$!s8$!sm$0p+01o!sT,=!vP%!vq3p!vdw!vP%Y!vP&X!vP&!$F%2!vG&9Q3cQ3f!vP,J!vPL>!vP%:!vP%!$>&$2H!tV$!vP,9!uz,C!vP%8!vP&7p+026p+025p!#@?%23!sT,!#;A$!vq4p!vdw!vP%]!vP&\!vP&!$?/2!vG&9Q3dQ3e!vP,!$7HK2B!vP%>!vP%!$7K$2L!tV$!vP,=!uz,G!uz%<!vP&;p+02:p+029p+02!sd$7!sT,E!sT%!vq3p!vdw!vP%a!vP&`!vP&!$8P2!vG$g01XN!$rE12PO!tk$M!u-$p!|x']O5!%%i$!s8'2MO3g01Ycp+02!w3%!s],f0!sU&;Q1X!s8$O!$xC>!sf&!$us%2M!%+b$1[;!wp$!$y7&2Tp+02SQ1Up+02Q!sxAP!s}$!sx'!#o#$!tk%F!v=$f0O:!#D~$\SS3!#CB$!#JA$2FO1!#OB'!s3$!w`$2F!#@i$k!#e@$!#Ck%?!sE1!s@&3k!#AE-!#>?0!s|,!$[G/m!uR&!tC6!sG/g01]dS3l!sO,O1g01^kS3mQ1a!s\,!tl$jO1S3nO2O1!vn$`3S3o!u~$!t69!#Qk$!#Qq+!v51G!v5/G!s`+G!v5%p!v5:G!v5/p!v5BG!v59T!tC8!sG0!v0+GO1O1Q!v'/GO1Q!u{'Q!uv%N!sw9!ut/!#3H&U!#3HKI!#3H$E!z%%T!#3H$S!}]$!#3H+D!~r,N!~r%C!#3H%Bp+02Ap!#>J%2?p!#Be$!sT'L!sT%=p!#B=%!#3x8p!#3kg!#3H$h!#3H%!$1#%2O!#3H2!y40I!y4/I!vv+IO1O2!y1:!$-h-!sa+J!sE2!yGAJ!yG9W!ss8!sG0!yG+J!yG4J!yG5Q!sw9!|=1!uW4K!uW7K!sE2!uWAK!uW9X!ss8!sG0!uW+K!uW4K!uW5R!sw9!{v5Y!{vLM!{v%I!{v%X!{v%W!y|$!{v,H!{H,R!{H%G!{v&Fp!#9v-2Cp!#H3$!sT'P!sT%!|?3p!|2w!{v%l!{v&!$0K%2S!#XJ4!xm1M!xm7N!sE+N!xmFN!xm9[!ss8!sG0!xm+N!xm4N!xm5U!sw9!{D3!u;'O!sM+O!u;FO!u;9\!ss8!sG0!u;+O!u;4O!u;5V!sw9!{$3]!{$LQ!{$%M!{$%\!{$%[!y-$!{$,L!zR,V!zR%K!{$&Jp+02Ip!#HH%2Gp!#Lc$!sT'T!sT%!{I3p!{<w!{$$20!{$&!$/W%2W!{$6!xQ'Q!vc+Q!xQFR!xQ9_!sE/0!s0&!sG1!xQ+R!xQ4R!xQ5Y!sw9!zd-!tf1S!tf9`!sE/0!s0&!sG1!tf+S!tf4S!tf5Z!sw9!z71a!z7LU!z7%Q!z7%`!z7%!yj$2!z7,P!ya,Z!ya%O!z7&!#HW+Lp+02Kp!#PJ$!sT'X!sT%!zX3p!zKw!z7%4!z7%23!z7&[!$-U?2U!w|9!#?Q&V!w'+V!w|1c!w|,V!w|4V!w|5]!sw9O2O2g01aMS3qp+02ap+02`p!wI'Up+01f!#LN&!s8$!#KO>!sd%!#KO&_!#LI%ba!#LI0fp+02e!#LI%c!#LI@b!s}$!sx'`!y;%!ti$Vp+023!#LI%!%9G$dES3rQ1up!uT&!#7r'yQ1v!s;,!~Y&!sM'!sB1!~Y,!#8[,!s|+W!s|7W!s|4W!s|+W!s|5!|3,g!|3L[!|3%W!uv%f!|3%ep!#Wm$!|3'V!{],`!{]%U!|3&!#P[$p+02!#5F$p!|a1^!|a&p!|^;p!|Qm!|3%:!|3&9!|3&a!#7D4!w:+Y!w:7Z!w:4Z!w:+Z!w:7!se1[!se4[!se+[!#8R4!ww'k!wwL_!ww%[!ww%j!ww%ip!#Y<$!ww'Z!wI,d!wI%Y!ww&Xp!#Dn%!{M%!|8$T!sT,b!sT%!x@3p!x3w!ww%>!ww&=!ww&e!#<=5!v{']!v{4^!v{+^!v{3g01eYS3s!w$&!$'#K2!$'#$2!$'#$2!$'#$!tj%?!w$,!$'&+2!$'&$2!$'&%2[p+02Zp+02Yp!w7+!sT,!$'&$!wD/p!w7|!w$%!$'&%2!$'&%2!$'&,g01g5p+02np!wb0gp!#6L,!te$`O1Q1P!zo,o!vmL!%RM$2_!vm%n!vm%m!t9$f0O6i2B3ms'pB01!y8%hQ27Q!#;I$dp!#:O,a!sn%]p!w2Cp!v}~!v}0p!#44/!u$$9p!#=P%!#U[$!#bC2g01hOS3tQ!%_i&3u!$M7%!#t~$v!{U'gO2!s?'=!#{|&S3w!s/'x!sN&!s\%yg01i7S3zg01iSS3{!t,%f1O3pB0000i2C2Ha!w%$CS3|Q3yQ3z!si'=O2S3}!%Q='!sI$~f1g01j7S40g01jQS41g01k7S42!tE'O2Q3veS43O1S44Q3wQ1sg01kXS45O1Q16Q45O1g01lDS4!%i%&1lbS47!s3'm@S48g01mdS49!s;'nOS4:Q1NQ1Ng01nnS4;g01oNS4<Q!sL&Q!sG'Q4;g0202S4=Q18g020]S4>Q18Q1yO2S4?g021@S4@Q!s<%27O2S4AO4g021gS4BO7Q!s}9Q!sx$Q4AQ4@g022GS4C!s7$!sn%<O2S4DQ1EO3S4EO4Q4BO7O7g022j!su,;O2S4Fg023Lf0f2Q40g024>S4Gg024^S4HO2Q1ZQ!s6$5>f0f2O2Q4HO3dg025j!u?%f1O3O4S4Ii2D4__ffpB212Di2E8__varmap!s8$Ei2F5__wit!s5$FQ2!$YR&27!yd%27!x\$O2f0i2G7__arith!sT$Gi2H6__sat1!s6$Hi2I!s6%0!s6$I!s<%Q3uQ3xQ3|Q3~Q!xd'Q!x_/Q!xZ&Q!xU&Q48!v~9!w=@?Q!wz,8O2S4J!w&&!s^BJ!s^$!wW,Q4FQ4!u2%D!vC%!v:48!v:&8!v:+!v/%!ug%!us/S4KQ40!yt,Lp!#mb&dg026IS4M!#5V&29Q3WQ3ZO2S4Ng027VS4O!$$E'4P!~E'rO2S4QQ3y!s7&3`O2S4R!%[Z-S4SQ!#37$3\O2S4TQ!#3+'3\!#3+'3]!#3+'4U!s/'V!~G&!~o%3\!~o,!~i&4W!~i03]O2S4X!~i04YQ4O!#7$%dO!$RG&!u4%!s;'!s8,xO2S4Z!s4'!#KP&f!s^&!tq'!s+%!uL&2pO2S4[!uL,2p!#5R+q!uL,\!s/']!uL02p!uL5^!#570qO2S4_!uL1`Q4!#>T&!$5{%!$5i$!s3+!s>$S4a!uB+p+030!s<$!u=2!v=+i!#N/'!v=-i!v=$!sn-!s>&k!sS&!v23!|n/O!tB%!w9,!s6$O2Q!w%-p+032!w?&b!ss1g028GS4cp+03!x#&!$/I+x!$-b$4dO1S4e!s<%!sr&ag028hS4fQ1xg029ES4g!t5,O2Q4bO2O3!t3+9bS4h!sG,!$a$&!ta$i!#GF,!tz$3!s?&j!sO%4j!y00g02:IS4k!sP,!st$x!}$&l!}n'x!st&4!st&m!v@%4m!sO$!st-;0S4n!sP,Q4d!uw&!uI%5!$ZW+!sY,VS4o!sC-!sY+!tA%6!s<$!s0$!s[-<<S4pg02<XS4q!sM,S4reQ4rQ4!#@S%33!y:'!$2x+n!wP&sO1S4t!t:'!sT$4O1Q1aQ4fQ2nQ4g!s<-!yQ%!ye+!s:-!tc'Q4h!sB2!|c'!{?$u!w_/!sO&5!sO&S4v!wd&v!zb0Q4k!sP2Q2:!u7&2S4w!wd&2n!sy,6!sy+!{'&4x!wi0Q4n!sP2Q4s!wi+!sA&7!#Wp-!s^'o!sC3!s^+!tK+8!tK+y!s8,!sh,pQ4q!sP4zeQ4zQ!|C%?!t#&t!|,,@!wV/!s7%!wQ+!s5/!wL-!s=,Q!w<1p+03A!tE&{!w7&{!w73!sK,Q!w#1p+03B!sd&!%QD$Q4|!vz3!sK,!vu/p+03C!vp6!s>-!vk-p+03D!s<$!s0$!v^1!sC,S4}eQ4}!{Q,>!#8|&!#3e&!s>&?!{;+1x!xR,?!#8r'!x-,!s:,!{;5!sB'Q!#3i0!sD&@!sD&S4~!vw&~!#3n/!{0,!sP'Q!#3c0!sD&A!sn'50!w%%50!z}:!sP'!#3h-!sA&!%<H/!z}3B!s^4!tK+!%9$&S51!s8,!z}8!sP,2eQ52!wJ$!#?R%53!#3q,<!#3q$54O1!t;'r!{7'<!u#$!s\'5O2Q3`!w?,S56!wB$!sF'7Q3vQ29Q4RQ2:Q3`!#J1%S58!sV'9!w&$!sV':!zv$!tN$2!{+'<!t0$Q1`Q!$Bf$!vt+S5;!vw$!sc'<Q54!t~&55!vd-S5=!vg$!sN'>!sN,3`Q1r!sN,?!vM'!sQ'@eS5AQ5@f4Q43O1S5BQ58f;Q40Q41Q!#LT$!zM&4ieS5CO1S5D!z$6!%&|&S5EO2S5FQ2:Q5E!sb&fB!sw0!#30%4ueS5GO1S5H!~m3S!|Y%5I!zt%5I!sZ&fIQ!sX%J!tQ6!#u5&S5K!s]&K!s]'PQ!u0%L!t75!u'%M!sX&M!u$'5Q3zQ3yfVf0f1O2pB012AS5NQ3yQ3}!$N2$S5OfW!vV&PQ3wf8!s[&]!s[1QQ3yQ4_!s['Rf^!s[&SQ4\f;!s[&c!s[1T!s[$X!s['Ufd!s[&VQ4Up-0!s%%!zz$!s%8pQ45g02=cS5Wg02>OS5X!#P'$?8S5Y!s1&aS5ZQ!s%@g02@@S5[O1O1S5\O1S5]O1S5^O1S5_O1S5`O1S5aO1S5bO1S5cO1S5dO1S5eO2Q!tC$Q!t>$Q5dO2S5f!s:1cO2S5g!s4'[O2S5hO3!#iO$2@_S5iO2S5j!uG%Q!s/,W!sm'!sv+g!t#1bO2S5kQ!st'Q!so%l!sf'l!#Np&!sE%O3!#TY+2AKS5m!sk$m!vF%AiS5nQ18f4O2f2!s=%Q!s8%6O2S5of5!s;08O2S5pf8!#Ol&O4O4O4f1!sK&!s<&f3Q!t5-!sa&7O2S5q!sa/!sm3!#Pa&g02BGS5r!#Oo88!#U|9BkS5s!sB7f:O6!#Pe?g02COS5t!yu$!&;K%2S5ug02D2S5v!#Q_%3YO2!#Q/+2kQ1NO1Q!tu;!t>ADYS5w!v:$!tD%?O2S5x!s4&2BO2S5yO3S5zQ5vQ5u!#R{&!tC^!u;&!$&Z%O2!t#$y!t#Ig02E<S5{!wWN!tZG2vO2S5|!tX$x!#UVG!v-%!u@,!$WgE!$Yg>S5}!xA/!u@]!$YdSL!s%R>Q1dO1S5~!uC=!s$IS60O2S61!w;0S62Q!|J:;O6!{UH!vY]eO2S63!t^$!{r%LQ2a!}8$64!tn+5!tn;<O6!tlE!zx;!z%@!}U/{O2S66!zu'DO2S67O!u&-2gO2S68!{&I!t#$6!uv+~O2S69O3S6:!sw$!sE%!t;+2O2S6;O3!ze+S6<!~fa?Q4@Q!t{,!srf6!srg!w7&!w=/!&Ns%2S6=!vL'!w/$>O3!}/,5~O1S6?O2S6@O3S6A!ya-@O2S6B!y\+C!toguQ63!xj%6=!t$+D!t$+!#d=\!}E-E!tXBx!#d5/S6FO7O8!s$5!#dL:i2J4__x1pB012Ji2K4__x!#C#$Ki2L4__x3!s4$Li2M4__x4!s4$Mi2N4__x5!s4$Ni2O4__x6!s4$Oi2P4__x7!s4$Pi2Q4__x8!s4$Qi2R4__p!t>%Ri2S4__p!t>%Si2T4__p!t>%T!#D-D29f8Q1`f1!#<~$!#x|%f1f8O2f!s6'!#;'$f9O2Q2t!#GA%2vf3!sU+3f:O2Q5}O!#}x+60f3O2f<!s9-1ef:O2f>!sm%!s`%9!~^&G!sh$!s:%:!$z6&f9!}g&!%ap%:Q1yf;O2S6IQ6I!sT%!sW&gO2Q6?O2f;!sm/e!s7&!#i5&!t3$2:f:!#i3%!#L^$!s+\12J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$Tf0Q3^!u<'Rp+03ZO!$22%3!$%q3Q3W!sA,Q1r!sX&YO1p+03^p+03`p+03_!$nt-!s{'fhfxf|p!%,m&X!#vj&!#w'$Hp!#zp&oOE!#oE&U7__sat4!#oF$Ui2V!s7&!#l^$Vi2W2z!#os$Wi2X!sC%38!s7$Xi2Y!s7&7!s7$Y!sN'Z!s=&4!s7$Zi2[!s7&3!s7$[!sN'\2H!tG%\i2]2H!sl%]i2^3H1!sQ%^i2_3H19!s3$_i2`3H25!s3$`!x]+!#Q&+!yT&!#Q9'!xm%ei2a3H2!sj%ai2b3H2!u8%bi2c3H2!tF%ci2d3H26!s3$d!t2%i2e3H2!u=%ei2f3H2!tf%fi2g3H22!s3$gi2h3H2!uA%hi2i3H2!v^%i!u-'j3H1!tB%ji2k3H1!tB%ki2l3H1!tB%li2m3H1!uU%mi2n3H1!tI%n!s+$^i2o3H1!tB%oi2p3H1!tB%pi2q3H1!tB%qi2r2H!ud%ri2s2H!tG%s!s+$]i2t2H!t?%ti2u2H!t>%ui2v2H!t=%vi2w2H!u_%wi2x2H!tB%x!s+$\i2y2H!t:%yi2z!xI&!sI%z!s+$!xO%Zi2{!sC&!t2%{i2|!s7&!tO%|!s+$!yM%Xi2}!sC&!u2%}!s+$V!s+$Ui2~!zW&!t6%~i301HpB2130Q1JQ!&[u$2HQ!&[e02hQ!%1c%2hO4Q!&[Z%2if0O3Q!&[U&2jf1!&Y='2O2Q1_f3O1!&YA%4p+02k!su&l!&+\$4Q!$%T$mf5p+02cp+02^p!$&e&!$&?7O:!&`E%!%r+%2lQ22O2Q23!zn%2gO1!$'i+kO4!&`v'7!sG&hO1Q!&`T0!tQ$!&ap+Q!&ak&!sh%!&an:8!$Go+iO1!%2\%!&aT2p+02jO1!&aW2!&Zc%9!u:&o!u:&!&aM+!}4&2kO1Q1~O4g02E`S6J!w0%3:!$/T-3;!$/TKo!$-d$k!x,$3:O8p+039p+02Lf0O!#<;$B!$3M$!u9'rO2S6!%L;%!x+%33!#A@%!$]F%h!$/U%!$1M-!sU&ap+031!#:5%MO2!s>3cO2S6NO!&X0+30O2S6O!v^0mO1O2Q6OQ!t'%!t:$!y<,\!sz3!&Y^%!&YQ%Q2jQ6!$TT%!s6+N!s6,!s[$O2S6Pp!$1ON!$4j$M!ta&LQ2lf;!$4g-2Fh!$D'/3;!w}&Up!#m#%!$D'<37p!#r^$O4p+035O3S6Qp+034f;!}T36L!wW$O4S6R!}M+Hf:f9g02HE!sR$Hg02Hf!t]$Q!&b{?3!x}$7!tG'6O3S6SQ1fg02JHS6T!tB%f0O3S6UQ1ng02JeS6V!s>/WQ6UO2O6i312ivpB0131S6XQ!tm$g02KBS6Yg02K\S6ZQ2SQ6QQ1fQ!t''Q6RO3S6[Q1nQ!t#'!s:$Q6[O2S6\O5Q2tQ3Q!u1$;Q29!&s0%0Q6S!$bb+uf0O1!s{,!#4{034!z~&!|Y$4O4S6^O3S6!&v\+6_!tN1^O3Q6_O!{+$!$=u%!t/$1vf0O!$GY%!#bB%@O2Q!uO,!#?B'!#nN$1nQ6[g02MB!#f%$!s;$6\O2O5O2Q6Y!u5'f!ud$!t['[!sI$Q2q!tO%a!uw&!xI$!uw&2Hf0Q2!uw,6UQ!uE'6`Q6W!to,31O2!v]$!uP$!s/5!vo'g02NKg02O`f2O1f1f0O3!yQ?:p+039!yQ'8O3!tZ'f!wN=6!wN&b!z+%4S6cO3S6d!uq,d!wN1cO3Q6d!#HG$a!tb$!wA&i322fn!uV$!s4$32FA!s4$3O2i343cls!s5$4!w>%!$/p'4NQ4PQ4SQ4TQ4VQ4WQ!$,h,30O!$,h43!x_$Q!$,]332O!$,]74[Q4]Q4^Q!$+C&3:!#ur%!$&Q&:O!$'H/p+03<!#wN/!sp'!te'!#{e'!te/5!$+88!#z_'S6eO2S6f!sy0!$+>4<!ug-!s6$O!$+>3>!#lK$6g!tn3cp+03=!#sv%!$'{,>!#w7-!sh,O2Q6g!#zj3!sB%Q!$'a4?!tE&hO2S6iQ2:Q6h!w70!#zm%!sN%Q!$'T4!&Dh$S6j!{~&j!#zm6!&E5%!$'O1A!v4&!#zm2A!sT2!#{~&1!$'J%B!#zm4!sC%S6keQ6k!#zm+?!$#N'!$'&0@O!$'&6@O!$'&4!s:,!#zm4!sB'Q!$&w7A!y9+l!#Io$6l!z>0!#zm+!sP'Q!$&l7B!sn+!$/W%6m!#zm9!sP'!$&l5CO!$&l=CO!$&l;D!s^+!s5'!#zj7!sM'S6neQ6n!zs&K!wB1p+03L!$&i2L!w8,!s5/!z}2L!w-7p+03M!tE&o!w%&o!w%3!sK,!$&i5N!sd&p!vw&p!zz7N!vr4p+03O!vm6!s>-!$&i1P!s<$!s0$!zz5!sC%S6qeQ6q!zz,!&%j'!$&i1KO!$&i6!#zq&O2Q5E!zk7!&#8'!$&Z7L!sD&S6rO2S6s!vk$r!~g3!sS2!$&]8M!sq+!&o+$Q6t!zn:!sP'!$&]5NO!$&]=NO!$&];!%y&+!s5'!zn8!sM'S6ueQ6uQ53Q56Q57Q59Q5:Q5;Q5<Q5=Q5>Q5?Q5AQ5@Q5BQ58Q!$#67W!su+!$6B%6v!wS+!#~m3_!x]&w!sQ&w!{h'!#~f7Z!|h+x!sV&!&mj$O2S6yQ!#~b4_!tW&z!sT&!&c,$!#~b&5NQ5OQ!#~>,5QQ5RQ!#}r,5TQ5UQ!#}N0!s%2!#?S&!s%>!#{<1!#{&$\O2S6{!s:1ZQ5[!#g4$|Q5hO3S6}!#{D&6~!sn&!s/~!s/J!#|j0!s$;!$L|'!#{n-!#|+&2!#|+59O2S70f;!s5&;O2S71O4f5!#|1-f!sv15qf4!sk0:O2S72f;!sZ03!tL26Q5p!#|~0!#pe;!#x{:Q5S73!#i}U!#oX$nO2S74g02QYS75Q4?!#oa&6S76!#k-+!#j??uQ75!#kw$g02R@S77Q18Q74Q!#}|+LQ1{O1O!%/_$!s=%3RO2S78!#p{+8S79!#uQ|3VO2S7:!#{F0!#u>9=O6S7;!#pqg66!u|'jO2S7<O3S7=!tS1!#vNY!v$V!#~=%!#xH'g!~@$7>!#oA&7?!v0;>O6S7@!#}MY!#{G$!t5-A!t5;?O6S7B!#{Jz!#{?-2b!$#s'S7C!t^;@O6S7D!#{:~!#{:%MO2S7EQ!#{/1aO2S7F!#{/M7FQ69O3S7G!#z|+7EQ!#zq/!z-q!vW:AO6S7H!u%A!ts%!$'ZX!%]`DS7IO2S7!$]A&S7K!z|a!wM'S7L!uk;BO6S7M!$3wb!#z?%!t?-N!wy~!wy,CO6S7O!y|HE!w|'lO2S7PO3S7Q!vC$J!y|,!w1^E!#7EADO6S7R!w-kE!#7-I!#;JB5vQ!$hd%DQ1=Q2oO1O3S7S!t,g78Q!#=3-S7T!sua!wt%=!tig!$+1%!$;<g!#5i%xQ63O3S7U!$'~/!$'{_!sr$g02RcS7V!ww&6>O3S7W!#6]NWQ!sd+7WO!$,p%!xQ+!$+F8!$+PDpB012J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Qi354__x9pB0135i365__x10!s5$6i37!s5$1!s5$!$+P$R!s+$S!s+$Ti384__p4!sF$8i394__p5!s4$9i3:4__p6!s4$:i3;4__p!sj$3;i3<4__p8!s4$<!#KJ\4sg02SFS7!$iQ%S7Y!#P;$f2!#W&'f;O2f8!#S4,!#Mc$3Vf1O2S7Zf<!#`C%af6f7!$,b%!$,S-<O2f?O!$,D,<O2S7[f!&{Q'1`Q1e!sM$BO!$,G,!$9#$!$+U,;!$,D'8!&$Q,tQ29fE!sI&<!$8e$7\Q7I!t,'7[fF!s2%:Q1yf=!s[+I!s~,lO2!sX$S7]!tx/;O2S7^fJ!se-!ud%f;!''/$!vK%BQ1y!'_1&f?!st%1af@fA!s_$1!$-|&?!$-|,>!uM+>!$-|$@!v',!sP$eO2Q1nf@!#hw$7!#m8+7_!s>%7_!te%qO!$/Fd!s+A!$/dS35!s+$6!s+$7!$/v4!s>$8!s+$9!s+$:!s+$;!s+$<!%Cq&p+03j!&^o%qO!#g@,j!vs,Rp+03eO!&<v&!sM+!s@,O2!$122fO!$12&f!#HC$`!$15/1`Q7`Q5}O2Q3Z!#]`%!#bt$!sf-1r!#VJ%!s@%S7!tZ0vp+03dO1!%0Z$3d!$1q$jp+03k!s[%!t?+fPfhfup!&$a&dp!%GE&<p!%&2&L!#xc'\p!%>%%3!#|3$p+03;ORpB!$w>'U!$&P,W!$&s$!$'#,!s8%Z!s+$[!s8-\!s+$]!s+$^!s+$_!s+$`!zP'f!#pE%]!zL&b!zL,b!sA+7b!zO-e!sg$a!s+$b!s+$c!s+$!$0d%!s+$!sJ%!$}M$g!s+$!$3m$i!tQ-j!s+$k!s+$l!s+$m!s+$!$/v%!s+$o!s+$!$~'$q!s+$r!s+$!$/U%!s+$!$~:$u!s+$v!s+$w!s+$!$/7%!s+$y!s+$!$-~/!s+${!s+$!$-h/!s+$!$-]/!s+$~p!$-M$6aeO!$WW$ScQ2HQ6XO2O6O=!'ak2!#}246Qf;O7g02TD!sP-!'^/$p+03<!s\,p!$%w%!#|&%p+036f<Q6Kp!%:W&hp!$%R'!$$9/2!$%M$7cO2S7d!sA3!s<$eO2Q6PQ6!'N`'2U!&PH$!%EA,!$%@$!se3!$%;47c!$%;07e!$%;02!t#%!%3fUQ!#|7$3p+02op!$:{&kp!$,+$p!%3p'f9f7!#vzK1!#c0&7f!#3S/1!#v}93O!#v}6S7g!#w$5;!#35%h!#4|+;O!#w'3=!#kh/!sv'i!tq,!$sD'7j!tq06!#w104y!sj3k!#vw5!#v6$S7l!tb,=!u_%6i!sd1m!#ns%!#w-%7n!#vk/?!#vk2?!#f_&6h!$jO,7o!#no%!#vU%7p!#k5/6!${G%6!${G0S7q!#nh%!#vK%7r!#vg5!#ul$S7!'Xi%7s!$j]07t!#nn%!sN'u!#vm2!#uz$!$ji-7v!#nt%!#v=%7w!#vs2!'7c$!s0$!s\,x!#nz+!sF%S7yeS7zQ7y!#n}+!#us&S7{!#v|2AO!#v|6A!#v|+6l!vr/|!#o'+!#vR'7}!#rk/6m!vw&m!yt0S7~!#nt+!#vF'80!#vg8!#u]&S8!#;q%81!w%182!#nz+!sS,3!#vm5D!#vm4S84!#o$+!#v-'85!#vs5E!#vs0E!#o'+S86!#o-/!sP'S87eS88Q87!{+&!#v/$S89!#v|/M!#v|2M!w8+o!w8-8:!{+&!#v\%8;!w31!%0z%6p!w318<!{+&!#vU%8=!#vq5!#uv$S8!#DR%8>!w%2?!{+&!sN'@!#vw2P!vw5A!{+&!#vG%8B!#v}2Q!s?$!s0$!s\,C!{+,!sF%S8DeS8EQ8D!{+,!$rH'8F!#w-2LO!#w-6!#ur&O2Q6r!vr/G!{+,!#vk'8H!~}1tO2S8I!vz$t!#3$08J!{/,!#v_'8K!#w$8N!sG+!'+Z$Q8L!w+2M!{/,!sS,N!#w-5!&pR/!sd'O!{/,!#vG'8P!#w45PO!#w4/P!{//Q!{/0!sP'S8ReS8SQ8R!#w:bX!sx+T!zm%8T!vq&S8U!#w=5`!xr&V!sT&V!{C&S8W!#w@8[!}2+X!sY&X!sY+Y!#w@5`!t]&Z!sT&Z!t]+[!#wCU!#RG&!%B#1!#rx-!t&$\f!%B<'O4S8]!#r^B!#X,D!#Y{+S8^!#X|'8^!#VwH!u-'`Q1af0!#P,$!#6m%1af1!s7%!#>]-!#N_'f0p!#J}0p+03<O!$O-$!#J@x1`Q1fp+03]!#Ik~!#Ik~!#Ikj!#E6A7fQ!#DA17hQ7iQ7jQ!#Bu17lQ7mQ7nQ7oQ7pQ7qQ7rQ7tQ7uQ7vQ7wQ7xQ!#?0$7{Q7|Q7}Q7~Q80Q82Q83Q84Q85Q86Q!#;3$89Q8:Q8;Q8<Q8=Q8?Q8@Q8AQ8BQ8CQ!#7r$8FQ8GQ8HQ8JQ8KQ8MQ8NQ8OQ8PQ8QQ!#3rU!#3E$!~u%!~H%!}xo!}Yb!$jP/xQ6>O3Q6@!#rM%!#dl3!sqAxQ5v!#bh%7W!sl$!#b`&!~IT!~L&!#[i'!~Q%f1Q1nQ1nf2!sA,!~Y=m!~^$p+03;!~T~`!&Wk$3]!ti%p+03^!#Up$8_!to&!~i~!~i~!~ik!v=%3Q1nQ6]Q1h!v0$Q4cQ6]!#By$!#Id+!v\$5!v\&`!#Ij/8`!#EQ&1w!s3,!$6k+h!s;'!$AS26b!#<d%a!#<6%a!sb&!s`'k!sI'!#I\3!t]$7!t]&!sm'!&lI%8c!$9[3!sI&!#IU0!sj$!$sz%8d!sG%!$9Z0!s<'!#IN/!s]$9!s]&e!sG%8e!s],gQ!s<'!sW/!$m%%!s>'!#El'!$K1'!#Mo16!#Mo76!#Mo+4x!$=q6!%Gl+!w1$6fQ2:Q6e!vv4!sT%!%Gb+!v}-4y!ve%4y!$=B98!s\+!#MC39!#MC4!#E7+9!s^4!#B_':!#M=0:!$=B-g!sJ4!s_-;!s;-!#8HA5Q!%>V%!wD-!%B\+!#J/0C!#J/7C!#J/+51!wD7!'U:'!$B77D!#FE'f!{V&f!#J8/!w^,!sP'!#J28E!sn+!&nv%8g!wp:!sP'!#J+5F!#J+4!wp,F!s^4!tK+G!#I~0G!wp7!sJ,!s_-H!s;-!#R7$N!wA1p+03O!#Z:2O!w7'!#Q%&!s5%!wA-!s=,!$R15P!vG&h!w7&!$R-7P!w27p+03Q!sd&i!w,&iQ!$J25Q!w$4p+03R!v{6!s>-!sT+5Mp+03S!vb-p!%B|'!v]%p+03T!vX2W!#390p+03X!#Uf2!#L0&!si&!s5'!vX2X!#34-!vX/Y!s?$S8!#]}%8j!#3I2!sK,!#Uq5Z!sd&!&r4%8k!vX7Z!#3L3p+03[!#3G5!s>-!#Ue1\!s<$!s0$!vb2\!#33,p+03!#:p%18f5Q5GO1!ug+!&oH'!uX&f=Q5C!sF/!%gH$f8!yR&fE!sF2@!sF%@!sF'MQ43!sF/H!sF%H!%M:%fU!tN2P!sF%P!tN']!sF2!#QJ$f!x?+!#I70!#gA-!#I',!%ko45BQ4\f7!tk%!$II3Q1!#|tB1p!%H$$VoS8lQ!%G{&W[S8!%D[%XD!s-&e!%1N&8n!$IS,eO1S8o!$Bm$!%F@3!sj$Q!sV,^O2S8pO3S8q!$Gx%!tB'!sx,8oO1S8r!%H;'!sj,f!t2,!sS%_O2S8sQ6|!ss&5WQ6}Q5i!{x$2S8t!$IX%!s/]!$J68!$I~7!s+/70f7!%Fp,4!s2-!$JE'p!%H3'!$I:&;Q7!%H%2!$K/6;Q72O4!$J--f3Q5o!$IrF!$/XW:!#K`0!$FNF!s=:!$J#J6B!$J#'Q!$Iz43R!$Iu/1BO2S8u!#Li-!$Cyu4?Q!%Ar/8v!#NYC4@Q7!%@Z&!vQ~!vQ%!#Ok$6B!#P^$!v\<LQ1|!v\'x!vQO!$5&E<!t3'AO2S8wO3S8x!$7yO!%@qD!$@-P7@!y}B:!$?Rl!%B8+7!$GCu7D!wHG66Q7PO3S8y!uNn!%Cl'7H!$A_c8u!$?d/!sra!u[$8!$R[J!%D4D!%CT-!~8B!$Ay/8z!$==~012QpB013!$<G$!$<?$!$<{5!s>$!$<A$9!#>BS29Q7Zf;O2Q!$<1'5!$<1+<O2f:!$<131y!#i5${Q2:f2!#@S&!sf'Q1nf!#Tv$!sn,=O2S8|f4!sq-!#gz$9f:O2f5O!$<,&6G!$=,&7\Q!%B3&tQ29fB!sX&=!$;p$8}!$;p,!$;;$=O2fC!sX-EQ!$;[&7^!$<8%!uW%@Q1yO3S8~!sy,lO2S90Q1af>f?!sQ%!#^X&<!#^X,=!s?'f<!#j'$=!s{+<!#F_,!s+h!$:[~9!$:I-m!$:I6m!uy,Rp+03hO!$:I:h!$:I$ZfBfefA!sU/vp+03gO!$9D&g!#m+$mp+03op+03n!$9D,df:fGf;fjfxp!&RI&?!$0C'cp+036p+03=p+03>OL!|]$G!#^X,!#^j$!#^|$!#_0F!#aX$!#_`$!#`+$!#`P$!#`t$!#a@$`i3=2r4pB213=i3>2q!s2%>!sD$!#b<;i3?2r3!sP$?i3@2q!s2%@!sD$!#bT;i3A2r2!sP$Ai3B2q!s2%B!sD$!#bl;i3C2r1!sP$Ci3D2q!s2%!#3{$!#c+;i3E2r0!sP$Ei3F2q!s2%F!sD$!#cD;i3G1r!sO$Gi3H1!sr$3!&5g$!#cZ9!#n[~!#n[~!#n[~!#n[~!#n[_!#C80S91!#;[I!#D1$!$R2$!#o;%74O3Q4@!st,!#nSQ!%sG$S92Q2:Q1aQ1nf1!#eE+!#yy:Q1ip+045!#3n,:O!#nK~!tk%8!$xC$!tL%!$Hi$!#nC~!#nC~!#nCgg02YCS93!x9$r!s+$!,3j'Q1p!s7$!,3`%f0Q!,3U,Q1tp+03=O1O3i3I1zpB013Ip+02>g02YaS94Q1EQ6KO2S95g02ZKS96Q1r!#3l~!#3l~!#3l~!#3lg!$-@2nQ18!}Q%7!#Vov!$pl%!#Sq'98!#SqF!$da-3!&m7$!#T%3!t\:8vQ!%dz$!#4M@S99Q!%C/%`Q1ef0O2S9:!#bB$!'In$!#GA+!v<$;Q2:f1!%`R2!sp$<f0Q1rp!'_C%B!$R`~4QQ2!'Ly$!tV$S9=!#4G~!#4G~!#4GgO2S9>O6Q!#4I$7c!#9b&Q8`O!%Hw$I!#3O~!#3O~!#3O~!#3Ob!$fe\!s%&!#ei$l!#g;3!#hW'!s%$8rO1S9?O1S9@O1S9AO2O3S9B!#g^/9@O2S9C!#gr0`!#h?+q!&04'O3S9D!%4U'g02[V!s-%\?!tc$xO2!%4C$9E!#i=29AO!~c$F!s?&!tR+!tG,k!uC:a!u'%G!sE's!t&1]O2Q6{O3S9H!#he1!#ip$S9I!vM,!u5-Q!ts+!tc5!v7&?!u{+!tL58pQ!t?<J!t?&!s/,I!s/4!sJ~!%6~_!#k%67!#;'%<O2!#l,:!#lV$2f=!sQ&=!sQ$!%7??pf=!s^'1f=!%75A70!%75H!%4YD!s_;!%7R[1xO2S9K!#^E/O6!#^|N!#hk-9K!#g^&}O2O3Q8w!#l9~!#o7'!$x]+7!$|Cc=!$yV8!#fyh?Q7D!#fA<7A!#eoJ!sf:CQ7M!u&]!#OzD5x!%3S'!%3HI!%3:-5xQ6;O3S9L!#CT4!v}iOQ!%1G>7LQ!%+OH!%0&~!%0&,E!&?{A!vU,7PO3S9M!#lx/S9N!ua=!&7t<F!&7tI!#ku?w!#liO6E!w7D!%-8`!v8&!%-8g!$H`-!#w$&!$H`<!t0]6=!&3K+B!s}3!udAL!ud$!%,y&!#no:!#nw~!#nw$i3J5__x1!#H8$Ji3K!s5$3!s5$!sz%!#o=<B013:!s+$;!s+$<!#E'b!%+_08|f9!$5`-dQ!%,0&!sL/4fQ1xf=!%,,:4!%+^%!#m7$7f8!#o@+!sJ%2vf>!%+[&!#ns&>O2S9O!#nv&!#Pn&>O2fEO!%,&,6!%,&$!#n>%8}!s:&!%+{0H!sS&>!#kp$!#p-+9Of!s2&:Q1y!%-S$!sX$L!sX&9!%+x+!tk/9O2fM!s9$8~Q6I!v&&DQ!%+d&!#p@$AfB!#p@0A!#p@,!v/,A!#p@$B!s7+!,&J$Q1n!sW&!#S/,!s+}!#pde3!sh$3!sh%!%+MYk!#q&6kO2S9PQ!#q,-f!#q,;f!%+P6gO!%+P&!%Mm$9Q!%+P29Q!%+P1!$pc$!s3&k!$?=%!ss+!%+]'!sM%S9R!tg/w!sZ/vp!%+t&u!s0&p!$`a4m!sX$fPf\fhfvp!+-T&ep!'M8&=p!'/}&Mp!$|'&Up!'C6%34p!%#'&<O!#U1$!$aR|!t?$!+JT$S9SQ8_!$Ur~!$Ur~!$Urj!#eS$7dO2Q96Q7c!#Xz~!#Xz~!#Xz~!#XzhQ1!#eQ4!#eGD!#E<g3O6S9TQ!#D\>!s`:4O6S9U!#BYG!%F',7S9V!#D@M!#O[V!$<n$!#Je'S9W!#AhC!'2R0!#ANI!#@L&!x1+!#<R$!+5~$af0!$,<%X!#<U+f!#79$X!%91%O2S9Y!#=:%1!#gy,Q1af!%4h%9!$sg%9Z!&IV8!#:}&!#:5%!#9i$60p!#9T$Q9Pp!%<y%!#6]$UO!&@+$!%<2~1yQ9S!u+&S!&Em&!sH$!#hU~!#hU~!#hUc!#hR'!#uu$9!#FX$!#hK~!#hK~!#hK~!#hKf!#6LX!#3p998Q9T!#N:,9!~zK!~q&9Q9:!${Z'e!&u=$!}r3!&S<%!#s&%!$$O~3[!#@a~!#@a~!#@ai5Q!#rp,!}D%!'%S&f0!+B?%!}S%fc!sT'p+02?!-'`,F!s%N!-&0+3Np+03MfA!-&043OfBQ1UfAO!&EI?K!-#}$3B!+2H13M!&=g$JO3!&=r&I!-&0'Q2OQ2PfBO!-%~%3MO1O3Q!-%t/3I!$na%J!#NV$4Q!-%o%!&EaAO!t_&F!t_3Q!tT%N!t_,M!-%^&3!-'$$fSfD!wN&FQ6K!vI$UQ1OfH!&M>>p!'32$!t;1SQ!-$y&3H!tW3SO4S9[!-$|%Gp!&Le$[Q2\Q!&ME1M!$r+$9\!&8c%Q!-$[63!-'O%9]O2!s>3cO2S9^O2!-#a+!,~9$!sN3!%JS49]!%JS09^!%JS0K!ta%0p!%Iq/mp+02lf:f9f8f7!&LY$g!%J$$fQ2lfF!'^C-pB012@Q3!&3$%!w|%!--\23!--\$3OO3S9_p!zp'D!#>v%!'k,'3D!y&?PQ9_!xc'!xn$g02\!&M~,!sb?Q!th&HQ9[!sr$!yV,OO3Q9\fUfFQ9]!&VG'3FO!&VG+3JO4S9`p+03Ef1fNf0!%LwK!&5t&S9a!#Sz/J!%Lw&6s!#BV-S9b!%L`5T!#S8%c!#U7+TO!%L`3!%9@&!sv1d!tZ,!'}<&S9e!tZ0O!%L`0!$pd'Q!sV&!sy3f!%Lo5V!u\&g!tq,VO!&Dk3X!sL&hO2S9!%M/09j!$n>'!sJ%k!$qs/X!$qs2!sq%O2Q9!%M/-9l!$n:'!sl%m!$qo5Y!sB&!v%$oQ2:Q9n!st&!sm'p!$nC'!sQ%q!$qx5!%<G$S9r!#X]%r!%A309s!$nI'!sN%t!$q~2[!#X=%!%A%+9u!$nO'!sZ%v!%M?2\!s?$p!$nR-S9w!%E9+!sF%S9xeS9yQ9x!$z,+Y!xl+z!$~N2ZO!$~N6!&7y&O2Q6!$~N,S9{!$z3+!&8E'9|Q4uQ8Y!sJ'}!$yg+!%@O'9~!%M#8\!sG':!'@W%:!'@W0S:1!$ym+!sS,!$~b6]O!$~b3S:3!$ys+!sF'S:4!$~h5^O!$~h/^!%Dv,:5!%Dv/!sP'S:6eS:7Q:6!z|&!%%D$S:8!$v?/f!$v?2f!vx'!xD%!s5%S:!#g`,S:!%M4&!sC';!$vH5g!sB&<!#M+$:!&PI0S:=!{-&!sN'>!$vN5h!sB&!#e6%:?!wC2@!{-&!sN'A!$vT2i!w95B!{-&!sA%S:C!$vZ2!$xA$!s0$!s\,D!{-,!sF%S:EeS:FQ:E!{-,!'[/&S:G!%&82eO!%&86eO!%&8'!xX+!s:'S:H!w9/I!{@,!sH,J!%&P8!'\#&S:!'@h%:K!#3K0:L!{j,!sS,M!%&V8g!sG+N!wM&N!wM2O!{j,!sS,P!%&\5hO!%&\3S:Q!{j,!sF'S:R!%&b5iO!%&b/i!{j/S!{j0!sP'S:TeS:UQ:T!%Mba4!%al':!%M4%:!#9M$O2S:W!%Mb449!y;&!%M/%:!%M/':Y!%Mb74!'Vl&S:!#XK%:Z!sY+[!%Mb449!t]&!'cR%:\!t]+]!$S3~!$S32!$R^Kx!$%&,u!&5>/!#w4GS:^!tr&92!%Am$9Z!$R>6S:_f0p+04D!#kh$4!+\;$3NO!%M<~1`!#l~%o!~E$p+045!#G\$:`!%Ac~!%Ac~!%Acl!v:&EO1Q9]O2e!#ExB9aQ!#EB19cQ9dQ9eQ!#Cg19gQ9jQ9kQ9lQ9mQ9pQ9qQ9sQ9tQ9uQ9vQ9wQ!#?R$9zQ9{Q9|Q9}Q9~Q:1Q:2Q:3Q:4Q:5Q!#;m$:8Q::Q:;Q:=Q:>Q:@Q:AQ:BQ:CQ:DQ!#8:$:GQ:IQ:JQ:LQ:MQ:OQ:PQ:QQ:RQ:SQ!#3qU!#3D$!~t%!~G%!}w`!%X^:8\f!$QO&3!&B-$!$^C]!#iW$!~',=O3S:a!$'7O!sc%9L!&LL&FO2S:bO3S:cQ5vQ!st+!$'2NS:d!u}-`Q9XQ1af1f!#~|$1!#}O&!&xD%:e!tD&fQ1af2!v5$!#3W5!s+$LS:gf0!#xL$4>O1!#3b/4Dp!#W5%B!#wQ~1aQ:`!u%&hQ!+1@&!#3x$v!s0&O!%NY~!%NY~!%NYmQ1aQ9]g02^Fg02^fQ9`!&R-$S:i!vU,E!vU+E!vU&!#4D~!#4D~!#4D~!#4Dg!#hcS!#u`,9W!$\cC:jQ18!#sV%!#Nc%1yQ:e!~'1S:k!#>V%p!'zM$!sj$!}c}yQ!#>8~!#>8~!#>8py!#>1~!#>1~!#>1~!#>1h!$%|^!$#u,!#==?!#<|$!#~d+!#~`W9YQ1`Q:f!+<B,!#}[?4DO!$8>+4DO2!}n+f!#<S~!ts$h!ts$!}n~!}n~!}nn:i!u~%O@!'>R%FQ9]Q9`O4g02_np+03Vp+03U!&::%S!#M|$VfIQ1UfHO!#r1?Rp!&#m$!#i[$P!'15@R!#j=%!-qG23T!se%Q!#jM+P!#p}'!-p~$fVfGp!#q`$ap!&+@$2O2S:lQ2FfJf6f`f1f!'0CL!&%?':m!#T8&!s>'!#gu$8I!{C+000S:n!#jN5U!#U;%o!{G+3UO2S:p!#jQ2W!#^m/!sy'q!t],P!#V/'r!t]0P!#jQ9R!#jQ8:s!#jQ5!#i_%:t!tt,W!uZ%9o!sd1u!#b;%!#iK%:v!#j9/Y!#j92!#i'$O2Q9n!#]s-w!#b-%!#iJ%:x!#]n/9r!$0#%!&|<0S:y!#ay%!#i=%:z!#j%5!#h}%:!-Z4$Q:{!#]R1|!#ay%!sN'}!#j%2!#YO$!#]H/~!#ay%!#iH%;0!#j%2]!s?&!{{$]!s_+;2!#a|+!sI'3eS;4Q;3!#a|+!#i/';5!#j+2[O!#j+6[!#j++8X!vu-;6!#aj+!#i`';7!#f&/:!%Zd$Q:!+<R0S;8!#aX+!#iN';9!#jD8!#i1';!'Z[%;:!w+1;;!#aX+!sS,<!#jD5^!#jD5;=!#aX+!#iT';>!#jD5_!sD+?!s8,!sn,@!#a[/!sS,AeS;BQ;A!{2&!#iL%;C!#jG/g!#jG2g!w;':<!w;/D!{2&!#iN%;E!w61?!w6&?!w62F!{2&!#iA%;G!#j,5!#i%%;!-Cv$Q;H!w+2I!{2&!sN'J!#j,2j!vz5K!{2&!#iL%;L!#j,2k!s?&M!s3$!s_,N!{2,!sI'OeS;PQ;O!{2,!#hy';Q!#j02fO!#j06!+F2+Q:K!vu/R!{2,!#i$';S!#3-/:N!vz&N!#3-0;T!{2,!#hn';U!#id8!#hQ';V!w+&V!w+2W!{2,!sS,X!#id5!#h~+!w6-Y!{2,!#ht';Z!#id5j!sD+[!s8,!sn,\!{20!sS,]eS;^Q;]!#igb!'C|&S;_!vt%;!'/>$O2S;`!#ig5!'D'$S;!%z2%;!%z2&S;b!#ig85!}5+c!sY&c!sY+d!#ig5:!t]&e!sT&e!t]+f!#QPV:^Q!#gQ&E!#Zm%?!#@S$O!#gQ~!#gQ'40O!#gQ&!$]9$S;g!&5y~!&5y~!&5y~!&5y,:mQ!#B21:oQ:qQ:rQ!#@T1:tQ:uQ:vQ:wQ:xQ:yQ:zQ:|Q:}Q:~Q;0Q;2Q!#<d$;5Q;6Q;7Q;8Q;9Q;;Q;<Q;=Q;>Q;@Q!#8d$;CQ;DQ;EQ;FQ;GQ;IQ;JQ;KQ;LQ;NQ!#5H$;QQ;RQ;SQ;TQ;UQ;WQ;XQ;YQ;ZQ;\Q!}HV!|s%!|K%!{v%!{NZdQ!#cB,?O1!{S04Ep+03N!#cB~!#cB%;gQ2FO2!#_h'!{f%v!s0&O2!{b~!{b~!{b~!{b~!{b~!{b~!{bVjQ!#a,&Ep+02o!#a,~!#a,%!#7l~!#7l~!#7ll!+hhC!$\uA4@Q:b!%%?'!+go:!+YJ$F!+g_+fLOH!'mz%GQ:l!/Il%2aJ!$JT0WfJQ1UfIO!#WI?S!#Vt%J!#Vt2U!#Vi$R!#Vt+QO3fHf7O8g02bgg02d8p!'KW&!'5BIL!s/02C!'5HB!s$$2g02eLp+03X!uN%KQ1Uf!-WT$3T!u6&K!u63V!u'%S!'p6$Rf!v2$Hp+03!s0$Pp+03Nf9f0f8p!+x,&Up!+x2/Tp!&t-&fOFQ1SfK!s`,!#Ee%IO1O4Q3sQ1OfL!$KbBH!$Kb2W!$Kb+L!u63W!/M]'!&o-$!$K_8Q!$v%&+03FQ2_fIfHfG!$Jt/!-VB$S;hO2!s>3cO2S;iO2fF!$L<$!$Kd&!sN3!$K\4;h!$K\0;i!$K\0OO2S;jp!$qZ&!uH$!ts$!uc$0!$Lm&!$K_$k!&qb%jQ2lfJ!'q:/fjfLp!&o1&!sv$Qp!wJ'!$Hm/!'vJ%fM!wKCI!wK3X!wK,M!wK3X!wK+!tT$j!'v`+fJ!$Jx+N!u6%!wG-!vo3!v#Dp+02hf0f7f3f2Q4KQ4!t?$SQ1FQ6JQ1]fM!uZ,N!uZCJ!uZ3Y!uZ,!,a?23Y!uZ+M!w0$!'y<4!/TQ/3R!z1-GQ2_fJfIfH!yI0!-Y|$S;k!z12P!z1&lO2Q;!/;}%!x3&!+-1%ff0!vT'!s`3!zC6k!zC2l!zC1!,PK$35p!wD6!$T1&!z@%l!'xT%kQ2lfK!z@,p+02NfMfLfZfK!u_%!to,!$Tt'YfXfTf;!$St&f6f3OJO5i3L3a3!'o9$LO\O7i3M3FP'pB213Mi3N4SCF!s4%Ni3O4SZ!sB&Oi3P3ZS!s3%Pi3Q3IZ!s3%Qg02hAQ6KO1g02iF!%]BE!#du'I!#RF'!#fT0I!#fT&5F!#Sy$!#T#&!#fT6!+\-%;!#fT,S!$Q|4U!#[9/!sv'p!tZ,N!#Rq'q!tZ0N!#fQ9P!#fQ8;r!#fQ5U!u\&sQ:p!$Qr2!#fm%;t!so3!#f\&!$@:$!#fY/W!#fY2!sk%O2Q;tO!&@}2!sB%!#ZK%9iQ2:Q9!&DB7!#gm$!#Z8/9n!#Y~$9nQ!&@[5!#gX$!#f22!#g7$Q!&@[3Z!sT2:{p+03[!sL,!#]h&!#g4%;veQ;v!#]e+X!#b|&!#en1YO!#en6Y!#en+!wy+!s:,!vA-!sB2Q4uQ6y!v6+!sD&!#g=&!#aN/8!-Y5$Q8XQ!&KQ8!#fv&!#eA5\!#eA4!#]2+\!s^4;!+;>&]O!'fP8!#fW+weQ;w!yQ&d!vO1p+03e!#dx2e!vE,!s5/!y[2e!v;+!#a$+9!#a$%9!{n0!yc&f!vN5:!&%-%:<!yc7g!vI4p!#eh'!yc5h!v?3Hp+03i!yc5!#ee&xeQ;!$W\,c!#aU&!#dG1dO!#dG6!$P&&!yc/!s:,!yc5!,+c'!#dP/!&G:$Q:H!}33!s\&!#f-&!}80:!-y|%:K!y{:!#eg&!#d25!#eF&!y{8g!s^4;!,]]%3h!y{:!#eH+yeQ;y!#clb!+%?&S;!'kt%;!'kt&!#ci5!'ds%;!+y'%;!+y'&!#cf8!,#Y&S;|!sV&|!sV+!#cc3!%UJ%;}!sQ&}!tT&!#RTV99Q!%iu+!$&Q$!#RR{!%ib~!%ib~!%ibi!#?LB;mQ!#>n1;oQ;pQ;qQ!#=;1;sQ;!'u[H!#6U$\!#3A0p!#yH$!#=$0]!{1';1!#6K3]!~{5!#6{$^!zH&!+}W%;!+}W3!sK,!#3'/6!/VV%6z!#6X6_!~~4p!&}f'!#6X4`!sT2!th%a!s<$!s0$!#6b4!sC%S<0eQ<0!#6b+^!#=G9_!#=G7_!#=G+;?!#6S6_!#=8,!~P43`!~P'<1!v[%<1!#:52!sP2!#|=8a!sn+!$K>%<2!#6w9a!#=t<b!#=t>b!s^4!tK+c!s^+!s5'!#7-7!sM'S<3eQ<3!zT&j!w31p!%F7$!#>'0k!w%+M!zT4k!v|57!#sW%7!&nc3p!'MP+!ve/9R!#D^%R!zG7m!vN4p+03n!vI6!s>-!#{X1!+-`$!s0$!zG5!sC%S<4eQ<4!zG,i!#>'9j!#>'7j!#>'+;[!zG7j!#=t6!x2+k!#:t&<5!zG&5!}|3!sP2!#{R8l!sn+6!zG&6!zG:l!#>@<m!#>@>m!s^4!tK+!/vz+!s5'!zG8!sM'S<7eQ<7f4!&a\0!sv,o!sO+!,JY%<!&b8';!&a00!#=&%7!x8&!#E:%<!#E:&!#>X1!t,%42!{w+!+aR$Q<!#{X$!,+s$C!t,7!t\%;!sU&;!t\'P!&aa$58!%7/]!$Ze:!%oe&!s63!%q+08\f2!%qI/!%pX,O!+$NY!%DlF!+s`'!%`Z_!sr%4D!sr38vO8!%oWD8z!tKD!%f]95Q9U!t=/z!%`zQR!x',9;Q3yQ8{!{V%!{\&!|-$f1!|V$!yc'ef3O2f4O!&LN&3!|t-!s+2!$]$0!%;E'Q3`fgp!,^A&=O!+^v$!%;Oya!#D\~!#D\~!#D\gO3O6i3R2KPpB013Ri3S3ST'!s3$Si3T3MI!s3%Ti3U3SOE!s3$Ui3V3HA!s@%Vi3W2L!s?%W!yL$!,SD$!+qz$!+So$!+qj$!+rz$!+rr$!#c?$!&W;$8i3X3a2!su%Xi3Y3a1!s3%Yi3Z3a0!s3%Z!sS$9!s+$:!s+$;!s+$<!s+$>!s+$?Oni3[3HA!&L<$[O5i3\4SZS!%=c$\i3]4SZP!s4%]i3^3CW!s3%^i3_3C!sN&_i3`3!s['`i3a3FR!s3%ai3b3ST!s3%bi3c3R!s3&ci3d3MI!s3%di3e3WM!s3%ei3f3MU!s3%f!tv$=OlO7i3g3BZ!%if$gi3h2_H!s2$h!+S4$n200100001012!s/$0!'pu$0i3i3BZ!s3%i!sS?2!sS$j4INZ!s4%j!t/%i3k4BM1!%kg$k!t=El4BTO!y9%l!sT+1!sT;m2BN!s2$m!sREn2BK!s2$n!sR?212Ai3o3INB!u=$oi3p3INL!s3$pi3q3_H!v}%qi3r3_H!t-%r!uPC!w5Ks3RW!%nn$s!uIEt3RW!%oR$t!sSEu3R!z?&u!uwA30i3v3AHI!s3$vi3w3ALO!s3$wi3x3LO!sM%xi3y2LI!sy$yi3z2P!s2%z!u\E{2S!sR%{!u-E|2PS!s2$|!sRE}2S!+[#$}!sRE~2SM!s2$~!sRD402S8pB0140!sRE12S!s2$41!sRE23PV!u#$42!sSE33PV!u$$43!sSE43PV!u%%4!sSE53PV!u&%5!sSE63SPL!sS$6!sSE73SPH!sS$7!sSE84SP!#30$48!sTE92G!{5$49!{5D4:1!~Y$4:i4;2MR!s2$;i4<3SZ!yr$4<i4=3SZP!s3$=i4>2CW!s2$>i4?3C!x@&?i4@3OPQ!s3$@i4A2!se&Ai4B3SSZ!s3$Bi4C3IK!s@%Ci4D2Z!wP%Di4E2Z!}g$4Ei4F2Z!u7%Fi4G3IN!sd%Gi4H2U!sK%Hi4I4FST!u3%Ii4J3PV!wB%Ji4K4S!#6%%4Ki4L3LO!tA%Li4M3LO!yn%Mi4N2RT!s2$Ni4O2S!s2%Oi4P2M!};$4Pi4Q2B!yq%Qi4R2L!v@%Ri4S2H!sn%Si4T2F!t<%Ti4U3GEO!s3$Ui4V1!v0%Vi4W2fc!s2$Wi4X2F!sn%Xi4Y3x3!uc%Yi4Z3x!#5g$4Zi4[3x!#<X$4[i4\3x2!vJ%\i4]3x!#=M$4]i4^3x!#=`$4^i4_3x!#=s$4_i4`3x!#>-$4`i4a3x!#>A$4ai4b3x!#>T$4bi4c3x!#>g$4ci4d3x!#>z$4di4e3x1!tP%ei4f3x1!tP%fi4g3x1!tP%gi4h3x!z[&hi4i3x1!tP%ii4j3x1!tP%ji4k3!&#W%4ki4l3!&#s%4li4m3!+-,%4mi4n2!+-W$4ni4o2!,3[$4oi4p2!,3u$4pi4q2!,47$4qi4r2!,4Q$4ri4s2!,4y$4si4t2!,5I$4ti4u4rest!s4$ui4v3bzb!s3$vi4w2k!y3%wi4x3blk!s3$xpB012@i4y4mode!s:$yi4z3opq!s3$zi4{2pv!s2${i4|2lo!s2$|i4}2sp!s2$}i4~1m!s1$~i502F!zl$50i513LB!zl$51i522L!yG$52i532!tu%53i541d!s1$4i553RNG!s3$5i563Lay!s3$6o").
Qed.

  (** THE WALK at HKA_ZC (ZiEndA1.iend_walkA's text with: the zc hooks in the z_stream, the state and the window at
      their blocks' own addresses, the z_stream in any listed block, the geometry / footprint / zero shadows given) *)
  Definition iend_walkZ : Prop :=
    forall (Lay : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout) (RNG : footprint) (d : DS) (st : PStateA)
           (LO LBL : list ablk3) (FK : list ablock) (m : mem)
           (ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (sp lo : Z) (ist : inflate_state) (z : zstrm) (pv opq mode W : Z)
           (bzb : ablock) (kS : ablk3),
      AHEAPa Lay RNG (psa_m st) (map to_ablock (LO ++ LBL) ++ FK) m -> lbl_relA (d_blocks d) LBL ->
      List.NoDup (map fst (d_blocks d)) ->
      mem_inv psegs m -> stk psegs m lo sp -> rt_cellsA m ->
      ATOP + 4096 <= lo -> lo + 64 + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_STACK <= sp -> sp mod 16 = 0 -> sp <= al_top Lay ->
      rng RNG lo (al_top Lay - lo) ->
      In [AFREE_PC; A_IE_RA_W] (al_U Lay) -> In [AFREE_PC; A_IE_RA_S] (al_U Lay) ->
      (* the z_stream, inside a listed block (a library-free one: LO's or a fake frame) *)
      In bzb (map to_ablock LO ++ FK) -> ab_addr bzb <= pv -> pv + 112 <= ab_addr bzb + ab_size bzb -> pv mod 8 = 0 ->
      0 <= opq < 2 ^ 64 ->
      (* the walk's geometry, footprint and zero shadows *)
      aieA_geo sp lo pv (ab3_addr kS) -> aieA_fp RNG sp pv (ab3_addr kS) ->
      shz0 psegs m (pv + 56) 32 -> shz0 psegs m (ab3_addr kS) 96 -> pv + 112 <= lo ->
      (* the state's block, the window's when there is one (two ids) *)
      bmapA (d_blocks d) LBL (is_self_blk ist) = Some kS ->
      ab3_addr kS + 96 <= ab3_addr kS + ab3_size kS ->   (* release path: the state's footprint from its block *)
      match is_window_blk ist with
      | Some iW => exists kW, bmapA (d_blocks d) LBL iW = Some kW /\ W = ab3_addr kW /\ iW <> is_self_blk ist
      | None => W = 0
      end ->
      (* the cells inflateEnd reads *)
      rw_cells psegs m (pv + 56) (aie_strm (ab3_addr kS) AddrA.f_zcalloc AddrA.f_zcfree opq) ->
      rw_cells psegs m (ab3_addr kS) [C8 (wz pv); C4 (wz mode)] ->
      rw_cells psegs m (ab3_addr kS + 88) [C8 (wz W)] ->
      IE_HEAD <= mode <= IE_SYNC -> Inflate.inflateStateCheck ist = false ->
      implMDA RNG (zliftD (amallocD RESV) afreeD req_zc G0 (fun hk => Inflate.inflateEnd_m hk ist (mkZCall [] 0 z)) d) st
        (fun r st' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk Lay RNG RNG' /\   (* release path *)
           exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
             ms' = MS (mkR ra (wz sp) gp (wz RATP_A) t0' t1' t2' s0 s1 (wz Z_OK)
                           a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR (ret_pc ra) fc None m' (seg_rom psegs)
             /\ fst r = zret0 z Z_OK
             /\ snd r = sd_blocks d (bremsA (ie_freesA ist) (d_blocks d))
             /\ AHEAPa Lay RNG' (psa_m st') (map to_ablock (LO ++ lremsA (ie_freesA ist) (d_blocks d) LBL) ++ FK) m'
             /\ psa_so st' = psa_so st
             /\ mem_inv psegs m' /\ stk psegs m' lo sp /\ rt_cellsA m'
             /\ rw_cells psegs m' (pv + 56) [C8 (wz 0)]
             /\ (forall a, 0 <= a < 2 ^ 64 ->
                   aclient (map to_ablock (LO ++ lremsA (ie_freesA ist) (d_blocks d) LBL) ++ FK) sp a ->
                   ~ (pv + 56 <= a < pv + 64) ->
                   m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None)))
        (MS (mkR ra (wz sp) gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz A_IE) fc None m (seg_rom psegs)).

  Theorem iend_walkZ_ok : iend_walkZ.
  Proof.
    unfold iend_walkZ.
    intros Lay RNG d st LO LBL FK m ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      FR fc sp lo ist z pv opq mode W bzb kS
      HA LR NDB MI ST RT LOA LOS SP16 STOP FSTK TW TS INZ Z1 Z2 Z8 OPQ GEO FP SZP0 SZS0 PVL BS SSZ WIN ZS CS0 CW MR CHK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_STACK in LOS.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof (proj1 ST) as LO0.
    pose proof GEO as (_ & _ & SPH & _ & PV0 & _).
    pose proof (In_LOFK LO LBL FK bzb INZ) as INZ0.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA INZ0) as (BZ0 & _ & BZT).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BZ0.
    (* the z_stream's block: its cells at any later heap that lists it *)
    assert (ZPRES : forall (LB' : list ablock) SP (m0 m' : mem) A cs, apres LB' SP m0 m' -> rw_cells psegs m0 A cs ->
              In bzb LB' -> pv + 56 <= A -> A + Z.of_nat (cells_size cs) <= pv + 88 -> rw_cells psegs m' A cs).
    { intros LB' SP m0 m' A cs KP RC IN B1 B2.
      eapply (rw_cells_pres_blkA AI); [exact KP| exact RC| exact IN| ..]; lia. }
    (* the model's head: the frees logged, the replay, the tick *)
    unfold zliftD. apply A_zallocA.implMDA_getD. cbv beta.
    rewrite (inflateEnd_runA _ _ _ _ _ CHK). cbn [zg_log zg_tick zg_sched32 zg_cfg zc_strm].
    rewrite app_nil_r, rev_iend_freesA.
    eapply (A_hookF.implMDA_bindD RNG (replay (map ZF (ie_freesA ist))) _ d st
      (fun (pr : unit * DS) (st' : PStateA) (RNG' : footprint) (ms' : machine_state) =>
         snd pr = sd_blocks d (bremsA (ie_freesA ist) (d_blocks d))
         /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk Lay RNG RNG' /\   (* release path *)
         exists (m1 m' : mem) (u5 u6 u7 u10 u11 u12 u13 u14 u15 u16 u17 u22 u28 u29 u30 u31 : word),
           ms' = MS (mkR (wz A_IE_RA_S) (wz (sp - 64)) gp (wz RATP_A) u5 u6 u7 (wz (pv + 56)) (wz (pv + 72))
                         u10 u11 u12 u13 u14 u15 u16 u17
                         (wz (pv + 80)) (wz SHB) (wz (shadow_of (pv + 56))) (wz (shadow_of (pv + 72))) u22
                         s7 s8 s9 s10 s11 u28 u29 u30 u31)
                    FR (wz A_IE_RA_S) fc None m' (seg_rom psegs)
           /\ munch [(sp - 64, sp)] m m1 /\ wmono psegs m m1 /\ aieA_frame sp m1 ra s0 s1 s2 s3 s4 s5 s6
           /\ AHEAPa Lay RNG' (psa_m st') (map to_ablock (LO ++ lremsA (ie_freesA ist) (d_blocks d) LBL) ++ FK) m'
           /\ psa_so st' = psa_so st /\ mem_inv psegs m' /\ stk psegs m' lo (sp - 64) /\ rt_cellsA m'
           /\ apres (map to_ablock (LO ++ lremsA (ie_freesA ist) (d_blocks d) LBL) ++ FK) (sp - 64) m1 m'
           /\ rw_cells psegs m' (pv + 56) [C8 (wz (ab3_addr kS))] /\ shz0 psegs m' (pv + 56) 32)).
    - (* ===== the replay ===== *)
      unfold ie_freesA. destruct (is_window_blk ist) as [iW|] eqn:EW; cbn [oblkA app map].
      + (* -- with a window: its free, then the state's *)
        destruct WIN as (kW & BW & EWa & DWS). subst W.
        assert (BS1 : bmapA (blk_remove iW (d_blocks d)) (lremA iW (d_blocks d) LBL) (is_self_blk ist) = Some kS)
          by (rewrite LibRepAP.bmapA_rem; [exact BS| exact NDB| intros E; apply DWS; symmetry; exact E| exact LR]).
        eapply (aie_winZ Lay RNG d st LO LBL FK m sp lo pv opq mode iW kW kS bzb [ZF (is_self_blk ist)]);
          [exact GEO| exact FP| exact HA| exact LR| exact BW| exact MI| exact ST| exact RT| exact LOA| exact LOS
          | exact STOP| exact PVL| exact FSTK| exact TW| exact INZ| exact Z1| exact Z2| exact Z8
          | exact (LibRepAP.bmapA_In _ _ _ _ BS1)| exact SSZ| exact ZS| exact OPQ
          | exact CS0| exact CW| exact SZP0| exact SZS0| exact MR| ].
        intros RNG1 st1 m1 m2 u5 u6 u7 u13 u14 u15 u16 u17 u28 u29 u30 u31 MU1 WM1 FR1 LE1 HA2 SO2 MI2 ST2 KP2 SZP2.
        assert (LR1 : lbl_relA (blk_remove iW (d_blocks d)) (lremA iW (d_blocks d) LBL)) by (apply lbl_relA_remove; exact LR).
        eapply (aie_stZ Lay RNG1 (sd_blocks d (blk_remove iW (d_blocks d))) st1 LO (lremA iW (d_blocks d) LBL) FK
                  m2 sp lo pv opq (is_self_blk ist) kS);
          [exact HA2| rewrite d_blocks_sdA; exact LR1| rewrite d_blocks_sdA; exact BS1| exact MI2| exact ST2| exact LOA
          | exact LOS| exact SP16| exact STOP| exact PV0| exact PVL
          | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.rng_fpk; [exact LE1| exact FSTK|];
            apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.zapart_atop; lia
          | exact TS| ].
        intros RNG2 st2 m3 v5 v6 v7 b0 b1 b2 b3 b4 b5 b6 b7 v28 v29 v30 v31 LE2 HA3 SO3 MI3 ST3 KP3.
        rewrite ?d_blocks_sdA, ?sd_blocks_sdA in *.
        cbn [ZHooksD.replayD]. apply A_zallocA.implMDA_retD. apply evtF_done.
        assert (ZS1 : rw_cells psegs m1 (pv + 56) (aie_strm (ab3_addr kS) AddrA.f_zcalloc AddrA.f_zcfree opq)).
        { eapply rw_cells_transport; [exact ZS| exact MU1| exact WM1|]. cbn [disjoint_from fst snd cells_size csize aie_strm].
          repeat split; try exact I; lia. }
        pose proof (apres_stepA AI LO (is_self_blk ist) (blk_remove iW (d_blocks d)) (lremA iW (d_blocks d) LBL) FK (sp - 64)
                      m1 m2 m3 KP2 KP3) as KPF.
        pose proof (In_LOFK LO (lremA iW (d_blocks d) LBL) FK bzb INZ) as IZ2.
        pose proof (In_LOFK LO (lremA (is_self_blk ist) (blk_remove iW (d_blocks d)) (lremA iW (d_blocks d) LBL)) FK bzb INZ)
          as IZ3.
        cbn [snd]. rewrite bremsA_two, lremsA_two.
        split; [reflexivity|].
        split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ LE1 LE2)|].
        exists m1, m3, v5, v6, v7, b0, b1, b2, b3, b4, b5, b6, b7, (wz pv), v28, v29, v30, v31.
        split; [reflexivity|].
        split; [exact MU1|]. split; [exact WM1|]. split; [exact FR1|].
        split; [exact HA3|].
        split; [rewrite SO3, SO2; reflexivity|].
        split; [exact MI3|]. split; [exact ST3|].
        split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HA HA3 RT)|].
        split; [exact KPF|].
        split.
        { apply (rw_cells_hdA _ _ _ _ [C8 (wz AddrA.f_zcalloc); C8 (wz AddrA.f_zcfree); C8 (wz opq)]).
          eapply ZPRES; [exact KPF| exact ZS1| exact IZ3| lia| cbn; lia]. }
        eapply (zshz_keepA _ _ _ _ _ _ _ _ _ m2 m3 bzb); [exact HA2| exact HA3| exact IZ2| exact IZ3| exact KP3| lia| lia
                                                       | lia| lia| exact SZP2].
      + (* -- without a window: the state's free only *)
        subst W.
        apply A_zallocA.implMDA_prefix.
        eapply A_iendF.aieA_enter0_ok; [exact GEO| exact FP| exact ST| exact MI| exact RT| exact ZS| exact CS0| exact CW
                                       | exact SZP0| exact SZS0| lia| lia| reflexivity| exact OPQ| exact MR| ].
        intros m1 a3n MU1 WM1 MI1 RT1 ST1 FR1 ZS1 CS1 CW1 SZP1 SZS1.
        apply evtF_done.
        assert (HA1 : AHEAPa Lay RNG (psa_m st) (map to_ablock (LO ++ LBL) ++ FK) m1).
        { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame AI); [exact HA| exact MU1| exact WM1|].
          constructor; [| constructor]. left. left. cbn [fst snd]. lia. }
        eapply (aie_stZ Lay RNG d st LO LBL FK m1 sp lo pv opq (is_self_blk ist) kS);
          [exact HA1| exact LR| exact BS| exact MI1| exact ST1| exact LOA| exact LOS| exact SP16| exact STOP| exact PV0
          | exact PVL| exact FSTK| exact TS| ].
        intros RNG2 st2 m3 v5 v6 v7 b0 b1 b2 b3 b4 b5 b6 b7 v28 v29 v30 v31 LE2 HA3 SO3 MI3 ST3 KP3.
        cbn [ZHooksD.replayD]. apply A_zallocA.implMDA_retD. apply evtF_done.
        pose proof (In_LOFK LO (lremA (is_self_blk ist) (d_blocks d) LBL) FK bzb INZ) as IZ3.
        cbn [snd]. rewrite bremsA_one, lremsA_one.
        split; [reflexivity|].
        split; [exact LE2|].
        exists m1, m3, v5, v6, v7, b0, b1, b2, b3, b4, b5, b6, b7, s6, v28, v29, v30, v31.
        split; [reflexivity|].
        split; [exact MU1|]. split; [exact WM1|]. split; [exact FR1|].
        split; [exact HA3|].
        split; [exact SO3|].
        split; [exact MI3|]. split; [exact ST3|].
        split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HA HA3 RT)|].
        split; [exact KP3|].
        split.
        { apply (rw_cells_hdA _ _ _ _ [C8 (wz AddrA.f_zcalloc); C8 (wz AddrA.f_zcfree); C8 (wz opq)]).
          eapply ZPRES; [exact KP3| exact ZS1| exact IZ3| lia| cbn; lia]. }
        eapply (zshz_keepA _ _ _ _ _ _ _ _ _ m1 m3 bzb); [exact HA1| exact HA3| exact INZ0| exact IZ3| exact KP3| lia| lia
                                                       | lia| lia| exact SZP1].
    - (* ===== the tick's write-back and the return ===== *)
      intros [] d5 st5 RNG5 ms5 (ED5 & LE5 & m1 & m5 & u5 & u6 & u7 & u10 & u11 & u12 & u13 & u14 & u15 & u16 & u17 & u22
                                  & u28 & u29 & u30 & u31 & EMS & MU1 & WM1 & FR1 & HA5 & SO5 & MI5 & ST5 & RT5 & KP5
                                  & ZC5 & SZ5).
      cbn [snd] in ED5. subst d5 ms5.
      apply A_zallocA.implMDA_modify_ret.
      assert (FR5 : aieA_frame sp m5 ra s0 s1 s2 s3 s4 s5 s6).
      { unfold aieA_frame in *. eapply (rw_cells_pres_stkA AI); [exact KP5| exact FR1| lia| lia| cbn; lia]. }
      pose proof (In_LOFK LO (lremsA (ie_freesA ist) (d_blocks d) LBL) FK bzb INZ) as IZ5.
      pose proof GEO as (_ & _ & _ & SPL & _).
      (* release path: the state is freed; aieA_fpz from the z_stream's block at RNG5 *)
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_fakez AI _ _ _ _ _ HA5) as SCF5.
      eapply A_iendF.aieA_zfs_ok; [exact GEO| exact (aieA_fpz_fpkZ Lay RNG RNG5 _ _ m5 bzb sp pv _ LE5 SCF5 HA5 IZ5 Z1 Z2 SPL FP)
                                  | exact ST5| exact MI5| exact FR5| exact ZC5| exact SZ5| ].
      intros m6 b1 MU6 WM6 MI6 ST6 ZS6 SZ6.
      split; [exact LE5|].
      exists u5, u6, u7, b1, u12, u13, u14, u15, u16, u17, u28, u29, u30, u31, m6.
      split; [reflexivity|].
      split; [reflexivity|].
      split; [cbn [snd]; apply A_hookF.sd_alloc_n_selfA|].
      assert (HA6 : AHEAPa Lay RNG5 (psa_m st5) (map to_ablock (LO ++ lremsA (ie_freesA ist) (d_blocks d) LBL) ++ FK) m6).
      { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame AI); [exact HA5| exact MU6| exact WM6|].
        constructor; [| constructor]. right; left. exists bzb. split; [exact IZ5|]. cbn [fst snd]. lia. }
      split; [exact HA6|].
      split; [exact SO5|]. split; [exact MI6|]. split; [exact ST6|].
      split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HA5 HA6 RT5)|].
      split; [exact ZS6|].
      intros a Ha HC NX.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aheap_pres_weaken CI _ _ (sp - 64) sp m1 m5 KP5
                    ltac:(lia) (fun b Hb => Hb)) as KP5'.
      destruct (KP5' a Ha HC) as [E5 W5].
      pose proof (ZdEndA7.aclient_lt_atopA AI _ _ _ _ _ _ _ HA5 HC) as AL.
      assert (E1 : m1 (wa a) = m (wa a)).
      { apply MU1. rewrite wa_unsigned by lia. cbn [outside]. split; [lia| exact I]. }
      assert (E6 : m6 (wa a) = m5 (wa a)).
      { apply MU6. rewrite wa_unsigned by lia. cbn [outside]. split; [lia| exact I]. }
      split; [rewrite E6, E5, E1; reflexivity|].
      intros W0. apply WM6. apply W5. apply WM1. exact W0.
  Qed.
End Walk.
