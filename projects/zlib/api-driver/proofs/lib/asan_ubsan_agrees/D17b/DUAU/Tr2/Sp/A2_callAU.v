(*                      (                                     ;            ;                    fresh route,        layout):
   ROUTE KIT D17b/DUAU/Tr2/Sp/A2_callAU.v, the CALL part of the proof of the AU site Sites.a2A_call_stmtA_r2 (arm 2,
   uncompress / uncompress2): the AU port of          's ASan r2 text D17b/DUA/Tr2/Pf/A_A02_call.v (published         ) by
              's               and my tools                ,                ,                 AU changes:
   - the frame relation ac_s1 F = ac_sp F (r4), the carried real-frame cells of size <= 536 below 2^47;
   - the AU walk Pf/AU_A02_walk: uncompress2 returns to target_run+0x120c, then au2_s2r (j +0x2ac8); uncompress
     returns to the join target_run+0x2ac8 (the ASan branch roles swapped);
   - the AU window trace premise of ZcStmtA: ONE row [AMALLOC_PC; f_updatewindow + 0xf4] for both calls;
   - the shared close Sp/A1_zcloseA (        ) with ONE LAWS hypothesis and Lets (                  );
   - NEW: a2_zkeepsA / a2A_callpostA / a2A_callwalkA keep the stack AND its shadow from s1 up across the zc call
     (aclient_addr's shadow of [ATOP, 2^47)), which the AU scratch runs' shadow facts (pscratchA r4) need.
   At the RA-1 instance LIB / LibRepA.hpA. The ASan text's 11-15 provenance notes below describe its sources.
   Symbol plus offset only. *)
(* Modified by Theorem Labs, 2026-12. Share the output cells and reported lengths. *)
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Stream Require Output.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState InflateHead.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem InitMem MState SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA LibRepFullA FrameFlagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA ZdStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA A_hookStmt ZiBackStmtA A_infwStmt.   (* r2: A_hookF dropped (    copy below) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require AsanLawsA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA RtCellsHeapA ImplA ImplAKit FrameA FrameOccA Callee6a CalleeF6a Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA ArmKit25A ArmFrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA A_hsiteA A_zallocA A_sitesA A_ksiteS A_ksiteA RelroLawsA ShadowKitA A1_zcloseA NoteKitA.   (* r2: A_ipushPA dropped (    copies below) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A02_walk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require a2A_call_stmtA_r2.   (* r2: the arm-2 route *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require A2_modelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_A2_callAU () := KReplay.lz_vm "#$WKI;9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b4DUAU3Tr28ArmStmtA5actxA00C9!s~[LibA5ExecF9footprintI!st[3DUA6ModelA7PStateA00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00!sH<4list!sF?prod!wO_Spec8AsanCtrl4aptrI!v4=Z00C!yar8actx_okA!uY25Logic2eq!tAu5ac_s1!s|xpC<!s|h5AsanW=AMalloc_iface5AHEAP!u,s4ac_LC!}0f5psa_m!uvj2Sp7A_minvA3LBaC!{e;3appK!|JA2K!|JA1!~d>Z!~?I1!tQB1!{B83and00C56Stdlib6ZArith6BinInt1Z2le!th@!s{92or!sz>3add!{^wfr!u=>t!t]=pow!|?~<aclient_addr!t6~3aciC!xP8not!{wkZc7Zc!}h%zcXA!}h]Lib3Mem2waC4ELinuxProcessSemantics?!s<2>Riscv!sE+5wviewC:!uNd6DAUImg5psegsK!#;jB2!#9pu!y5$A!t#s7winArmA!{^<6modulo!x2`8RunConst4ATOP!~3wlo!s|s;ARM_STACK_A!u$wabC4!w9&5Lists4List2In!t;s6ac_buf!w<xb!#4Xo5ABase6al_top!t$v4ablk!s~v7al_fake!t%p;AFake!#7[$6FAKESZI!w3wblock!#F6xf!w3yb!#;jt!t%,size!#IT9x00K!wH}1!t&ykind02!zX|8fk_fsize!#:6sA_V_OFF!#<7sA_V_SIZE!v1j3D6A9FrameOccA7sm_free!z[v:AMALLOC_PC!#5qwl_U!w2j7LayoutA8amem_rng!x2s3V!#=%t9!x$&2!t$t;atraces_okA!#A|h7ATOP_!#Brj!st%hiK!#Wz:1!#KU}?AI_blocks_nodupI!#AJ55NoDup00!#K}78eq_ind_r!#B+69in_or_!#S~4!#Q6+2!s|87and_ind!#8X75False!t^:6or_ind!t><1!#Vst:blkA_rang!#7+s8ab3!#<\$!t#wsize!v,u8In_LBa_l!#3%sto_!#=C$!xh,!z'%7ListDef5skipn!y-23Nat3sub!#[^;6length!#Pc;3na!#[`>!sE$1I!sE@0!tb7add!#3H[6Common7RunDraw:atop!zA&!}>'9micromega;ZifyClasses;rew_iff_rev!#Q&<of_na!#Z&=max!sC=!w2$!tS@5mkrel!~X9iff_sym!t,34Znat5Nat2Z7inj_iff!t3Eapp!sn>8inj_succ!soB6!so$2!sp+5!so$8PeanoNa!yv,!t8=;!t8%b_!vV/!sm7add!uoC!sIA9is_nonneg!wf<8max_spec!sH<>pow_po!sp'!#7'74True!#at=:pow!tX'!v}59SatDivModCZ_mod!sP&!t?+!sW4:ZM!wa,!t8$!|<$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol!#gVA3!t6K2!u\N1!sR66VarMap1t!tA8!sD,2!sD@1I!sD?!wP75Tauto8GFormula08I!ugC7!sQ'0C!su;5eK!#>X4!#jd,uni!t\?4kind!vD8!t|36!sJF5!sJF3!sJF4K!v8L1!z3>5PExpr!{PF3Op2!spG4!sIE3!sIE!#oZ=!wt$1!t~I3!y&<8B!v<&!sH6!|7-CZ!sT$Checker_sou!y_?bool!#~6-!sF81!t@A=!t@0!sR6!|O&4find!#FO8!#H/$!#H,6:skipn_all2!#7J2Peano2l!#7H5!#8{,6inj_le!#I07!t%&pp!tG8!#Ah$!sE$!#Dns9scr_tailA!#ouki:A_hookStmt7hook_X!#Puj5RTlsA8RERRNO!#RuuA_DSLC_LO!t${HI!}3I!#5@F7!#WhjShadowA9s!s-$_of!#ED<di!#FF<7div_mod!#FG=ul!sC<=mod_pos_bound!sMAneg!sM25!v@$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#4I;:comparison!#Ba=7!sL%eK!#4P?!#>{/!#7rE5!sIE7!ta<6shift!#~?<?!sF%_div_pow2!yfr3SHB!#_Kq:HIGHMEM_LO!#ZE~!#ZE&!y{%s!#kCvAIMG_HI!u<~B!#\[+disjoint!#k;}!$6slSpFrame6A_SCR4!s}y3!s}y2!s}y!$:otwinVA!#\{uscr_neqA!#[y:3ma!#@Ru:lib_arenaA!#Av66in_map!#Cv;sy!$:zu=nodup_app_neq!#3Hu9in!#\q$s!y4s6alib_w!u&v8in!#4A$!#6Pvin!$#}$!$GV_9AsanEmbed4sha!#iO9ex!#Mz3!$>6,!#iju9!#fc%fkI!#7h|0K!#\h<1!|K89False_!#Mb4!#ef,fst!sC=snd!#;G}:AI_aci_imgC=!wYk9A2_callAU7A2CallA6a2_ALW!xdm8A_sitesA>shad_!#Hd+!t0zow_pin_hb!#Mfs6presFA".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
#[local] Abbreviation rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation FKBa c F' := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake c) F'
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize c)).
Ltac zl2c := unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength,
               OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength in *.
Ltac zl2w := unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength,
               OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength in *.

(* ===================================================================== *)
(*     LOCAL COPIES (                 ,            ): three small image-free helpers of modules that have no r2 home
   yet; same names, statements and proofs as         (replay count 0):
     rw_cells_split_CBA                        D17b/DUA/Zi/A_hookF.v l.121-135
     arena_chain_cellA20, pad0_20              D17b/DUA/Sp/A_ipushPA.v l.137-160 (its Section P20Q, Context rc)
   When A_hookF / A_ipushPA land in      , these go and the uses re-point (   ). *)
(* ===================================================================== *)
Section R15.
  Context {rc : runConstT}.

  (** a byte cell is its first k bytes and the rest *)
  Lemma rw_cells_split_CBA : forall (m : mem) A n k bs, (k <= n)%nat ->
    rw_cells psegs m A [CB n bs] ->
    rw_cells psegs m A [CB k (firstn k bs)] /\ rw_cells psegs m (A + Z.of_nat k) [CB (n - k) (skipn k bs)].
  Proof.
    intros m A n k bs Hk H.
    assert (L : length bs = n) by (destruct H as [[[W _] _] _]; exact W).
    assert (R : rw_cells psegs m A ([CB k (firstn k bs)] ++ [CB (n - k) (skipn k bs)])).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.InitMem.rw_cells_recast; [exact H| | |].   (* r2: A_hookF Imports InitMem; here qualified *)
      - cbn. split; [rewrite length_firstn; lia|]. split; [rewrite length_skipn; lia| exact I].
      - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. apply firstn_skipn.
      - cbn [cells_size csize app]. lia. }
    apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m A _ _)) in R.
    destruct R as [R1 R2]. split; [exact R1|].
    cbn [cells_size csize Nat.add] in R2. rewrite Nat.add_0_r in R2. exact R2.
  Qed.

  (** an arena block's chain header (U's arena_chain_cell20, over VmRepA's chain) *)
  Lemma arena_chain_cellA20 : forall m head ar LA b A sz, arena_chain psegs m head ar LA -> In (b, A, sz) LA ->
    exists nx, rw_cells psegs m A [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 sz)].
  Proof.
    intros m head ar. revert head. induction ar as [|[b0 t] ar IH]; intros head [|[[b' A'] sz'] LA] b A sz CH Hin;
      cbn in CH, Hin; try contradiction.
    destruct CH as (Eb & Es & Eh & A0 & T & nx & CELLS & CH'). destruct Hin as [E|Hin].
    - injection E as E1 E2 E3. subst. exists nx. exact CELLS.
    - exact (IH nx LA b A sz CH' Hin).
  Qed.

  (** the 4 bytes below an 8208-byte arena block's payload: the high half of its size cell *)
  Lemma pad0_20 : forall m A nx, rw_cells psegs m A [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 8208)] ->
    bytes_at psegs m (A + 16 - 4) (to_bytes [0; 0; 0; 0]).
  Proof.
    intros m A nx CC.
    (* r2: qualified names (A_ipushPA imported Startup_kit and SysStep) *)
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m A
                         [C8 (Z_to_bv 64 nx)] [C8 (Z_to_bv 64 8208)]) CC) as [_ CS2].
    change (Z.of_nat (cells_size [C8 (Z_to_bv 64 nx)])) with 8 in CS2.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.SysStep.rw_cells_bytes_at _ _ _ _ CS2) as ZB2.
    replace (cells_bytes [C8 (Z_to_bv 64 8208)]) with (to_bytes [16; 32; 0; 0] ++ to_bytes [0; 0; 0; 0]) in ZB2
      by (vm_compute; repeat first [apply bv_eq; vm_compute; reflexivity | f_equal]).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_app in ZB2. destruct ZB2 as [_ ZB2].
    replace (A + 8 + Z.of_nat (length (to_bytes [16; 32; 0; 0]))) with (A + 16 - 4) in ZB2 by (cbn; clear; lia).
    exact ZB2.
  Qed.
End R15.

Section A2CallA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable INF_IMG : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  Hypothesis HCI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_ciA CI.
  (** uncompr.c's version string (the patched A2_callA's VERSU, at ZcStmtA.ZC_VER_U) *)
  Hypothesis VERSU : forall m, mem_inv psegs m -> glob_shzA m ->
    bytes_at psegs m ZcStmtA.ZC_VER_U [Z_to_bv 8 49]
    /\ exists vk, u8ro psegs m (shadow_of ZcStmtA.ZC_VER_U) [Z_to_bv 8 vk] /\ addr_ok ZcStmtA.ZC_VER_U vk /\ 0 <= vk < 256.

  (** [a2_loc_sliceA]: the arm's local at FB + o (o = 64: destLen, shadow byte + 8; o = 96: sourceLen, shadow byte
      + 12; FB = target_run's fake frame, 32-aligned) as the call's 8-byte slice: its shadow byte 0, the shadow of its
      64-byte window writable. The window starts at FB + 32, + 64 or + 96, so its shadow lies inside the sixteen bytes
      after the header's four *)
  Lemma a2_loc_sliceA : forall RNG (m : mem) FB o k,
    FB mod 32 = 0 -> amem_rng FB 512 -> (o = 64 /\ k = 8) \/ (o = 96 /\ k = 12) ->
    u8ro psegs m (shadow_of FB + k) [Z_to_bv 8 0] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped m (shadow_of FB + 4) 16 ->
    rng RNG (FB + o) 8 -> rng RNG (shadow_of FB) 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.slice_okA RNG m (FB + o) 8.
  Proof.
    intros RNG m FB o k F32 AMB OK U4 MAP RD RS. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.slice_okA.
    intros P n H1 H2 H3.
    assert (F47 : 0 <= FB /\ FB + 512 <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in AMB; lia).
    assert (SP : shadow_of P = shadow_of FB + k)
      by (rewrite !shadow_of_div; clear - H1 H2 H3 F32 F47 OK; Z.div_mod_to_equations; lia).
    split; [| split; [| split]].
    - exists 0. split.
      + unfold shz_last_ok. left. reflexivity.
      + unfold shz_bytes.
        assert (NS : nshz P n = 1%nat).
        { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          assert (E8 : (P + n - 1) / 8 = P / 8) by (clear - H1 H2 H3 F32 OK; Z.div_mod_to_equations; lia).
          rewrite E8. replace (P / 8 - P / 8 + 1) with 1 by lia. reflexivity. }
        rewrite NS. cbn [Nat.pred repeat app]. rewrite SP. exact U4.
    - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win. split; [unfold amem_rng in *; lia|]. split; [lia|].
      assert (RB : exists R, R = 64 * ((FB + o) / 64)) by (eexists; reflexivity).
      destruct RB as (R & RE).
      assert (RB : FB + o - 32 <= R <= FB + o /\ R mod 64 = 0)
        by (subst R; clear - F32 F47 OK; Z.div_mod_to_equations; lia).
      clear RE.
      exists R, (R + 64).
      split; [exact (proj2 RB)|]. split; [clear - RB; Z.div_mod_to_equations; lia|].
      split; [lia|]. split; [lia|].
      unfold shw. replace (R + 64 - R) with 64 by lia.
      assert (NS : Z.of_nat (nshz R 64) = 8).
      { rewrite nshz_val by lia. clear - RB. Z.div_mod_to_equations. lia. }
      rewrite NS.
      assert (SR : shadow_of FB + 4 <= shadow_of R /\ shadow_of R + 8 <= shadow_of FB + 20)
        by (rewrite !shadow_of_div; clear - RB F32 F47 OK; Z.div_mod_to_equations; lia).
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs.
      assert (SFR : 0 <= shadow_of FB /\ shadow_of FB + 64 <= 2 ^ 60)
        by (rewrite shadow_of_div; unfold SHB; clear - F47; Z.div_mod_to_equations; lia).
      split; [lia|]. split; [lia|].
      intros i Hi.
      unfold wview. destruct (m (Mem.wa (shadow_of R + i))) eqn:E; [discriminate|].
      exfalso. refine (MAP (Mem.wa (shadow_of R + i)) _ E).
      rewrite Mem.wa_unsigned; lia.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RD| lia| lia].
    - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RS| |];
        rewrite shadow_of_div; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, SHB;
        rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - H1 H2 H3 F32 F47 OK; Z.div_mod_to_equations; lia.
  Qed.

  (** [a2_map16A]: the sixteen shadow bytes after the header's four are mapped: the locals' shadow cells around the
      two locals' own bytes (the kit's rest at (32, 8, 4) and (64, 8, 8)) and those two bytes *)
  Lemma a2_map16A : forall FB (m : mem), AddrAU.img_hi <= shadow_of FB + 4 ->
    rw_cells psegs m (shadow_of FB + 4) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.a2A_call_stmtA_r2.a2_band_sh ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped m (shadow_of FB + 4) 16.
  Proof.
    intros FB m HI SA x Hx.
    pose proof (A_zallocA.cells_mapped m _ _ SA HI) as M1.
    change (Z.of_nat (cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.a2A_call_stmtA_r2.a2_band_sh)) with 56 in M1.
    apply M1; lia.
  Qed.

  (** [a2A_preA]: the call site's zc_preA from the opened invariant at F (      's a1A_preA at uncompress's traces:
      inflateInit2_'s state ZALLOC, inflateEnd's two frees; and uncompr.c's version string) *)
  Lemma a2A_preA : forall (F : actxA) RNG (d : DS) s (m : mem) c LA LBL errv (ra : word) (fc : bv 32),
    actx_okA F -> ac_s1 F = ac_sp F -> fpA F RNG ->
    MemInvAo LIB LibRepA.hpA AI glob_shzA F RNG d s m c LA LBL errv ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 2 ->
    d_alloc_n d + ZcStmtA.ZC_TICKS_A < 2^31 -> dinv d -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
    ZcStmtA.zc_preA AI RESV (ac_L F) RNG d s (ac_lb F ++ LA) LBL (ac_fk F) m ra
      (wz (ac_s1 F)) (wz RATP_A) fc (ac_lo F) ZcStmtA.UNZ_MALLOCS ZcStmtA.UNZ_FREE_RAS ZcStmtA.ZC_VER_U.
  Proof.
    intros F RNG d s m c LA LBL errv ra fc AOK ESP FP MO ARS SM2 TK DI RA FRM.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof VAB as (VAB1 & SMF0 & SMF32 & ATR).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ESP as ESPn.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RTC & SZS & SW & SZV & GLOB & VH & PEN).
    fold (LBa F LA LBL) in HP.
    destruct LR as (HA & LX). pose proof LX as (_ & _ & LRL & _).
    pose proof RTC as (SHB0 & UAR0 & _).
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in UAR0.
    destruct (stk_split psegs m (ac_lo F) (ac_s1 F) (ac_sp F) STK ltac:(unfold ARM_STACK_A in *; lia)) as [STL _].
    pose proof (VERSU m MI GLOB) as (VB & VS).
    assert (SPU : bv_unsigned (wz (ac_s1 F)) = ac_s1 F)
      by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.unsigned_lit by (unfold ARM_STACK_A in *; lia); reflexivity).
    unfold ZcStmtA.zc_preA. rewrite SPU.
    split; [rewrite <- app_assoc; exact HP|].
    split; [exact ARS|]. split; [exact HCI|]. split; [exact LRL|]. split; [exact AEF|].
    split; [exact (vw_sched32 _ WF)|]. split; [pose proof (vw_alloc_n _ WF); lia|]. split; [exact TK|].
    split; [exact (vw_cfg _ WF)|]. split; [exact (di_ids _ DI)|]. split; [exact FAKR|]. split; [exact UAR0|].
    split; [rewrite <- app_assoc; exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.NoteKitA.sm_free_LBa F LA LBL 2 SM2)|].
    split; [exact MI|]. split; [exact RTC|]. split; [exists errv; exact ERR|].
    split; [exact STL|]. split; [exact ALO|]. split; [unfold HIGHMEM_LO; lia|].
    split; [unfold ZcStmtA.ZC_STACK_A, ARM_STACK_A in *; lia|]. split; [lia|].
    split; [clear - A32 ESPn; Z.div_mod_to_equations; lia|].
    split.
    { unfold stk_shz0 in *.
      eapply (ShadowKitA.shz0_sub psegs m (ac_sp F - ARM_STACK_A) ARM_STACK_A); [| | | | | exact SZS];
        unfold ARM_STACK_A, ZcStmtA.ZC_STACK_A in *; lia. }
    split.
    { unfold stk_shw in *.
      eapply (ShadowKitA.shw_sub psegs m (ac_sp F - ARM_STACK_A) ARM_STACK_A); [| | | | | exact SW];
        unfold ARM_STACK_A, ZcStmtA.ZC_STACK_A in *; lia. }
    split; [reflexivity|]. split; [exact RA|]. split; [exact FRM|].
    split.
    { unfold ZcStmtA.UNZ_MALLOCS.
      repeat (apply Forall_cons; [apply atraces_inA; [exact ATR| unfold ATRACES_A; cbn [In]; tauto]|]). apply Forall_nil. }
    split; [exact UZ1|].
    split.
    { unfold ZcStmtA.UNZ_FREE_RAS.
      repeat (apply Forall_cons; [apply atraces_inA; [exact ATR| unfold ATRACES_A; cbn [In]; tauto]|]). apply Forall_nil. }
    split; [exact VB|]. split; [exact VS|].
    split; [exact FSTK|]. split; [exact FSTKS|]. split; [exact FIMG| exact FIMGS].
  Qed.

  (** errno is alib_w's last disjunct (ArmStmtA r25) *)
  Lemma a2_ALW : forall a, RERRNO_A <= a < RERRNO_A + 4 -> alib_w a.
  Proof. intros a Ha. unfold alib_w. right; right; right. exact Ha. Qed.

  (** [a2_presF_zcA]: the arm-level preservation across the call, over the contract's window: every client address
      of the arm outside the window is a client address of the call at target_run's sp, outside the call's write
      set (the destination is sc_out's payload, the two locals are inside the window, errno is in alib_w, the
      hook's counters in dsl.c's statics) *)
  Lemma a2_presF_zcA : forall (F : actxA) RNG RNG' (s s' : PStateA) (m m' : mem) LA LBL (LA0 : list ablk3)
      (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 dlen slc : Z),
    actx_okA F -> ac_s1 F = ac_sp F ->
    AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m ->
    AHEAPa (ac_L F) RNG' (psa_m s') (LBa F LA LBL) m' ->
    LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] -> 0 <= dlen <= 16384 ->
    (slc = ac_fr F + 96 \/ slc = 0) ->
    (forall a, 0 <= a < 2^64 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) (ac_s1 F) a ->
       ~ ZcStmtA.zcXA (A2 + 16) dlen (ac_fr F + 64) slc a ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    presFA AI F (winArmA F) m m'.
  Proof.
    ltac2:(KReplay.run1z (kr_t_A2_callAU ()) [] "#2a{p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3p'4g0000g001HS10Q10g002VS11Q11g003dS12g004GS13g004eS14Q!s%1g005JS15O1O1S16O1S17O1S18O1S19O1S1:O1O1g005oQ12Q13Q17!sS%;O1S1<pB1000S1=Q1=g006QS1>g0071S1?Q1?g007QS1@g008]S1AO2S1BQ!s-%CO1S1DQ!s%&@!s%-A!s%2g009;S1Ep,2rcfCO2g00:TS1F!sB%:nS1GfD!tu$<DS1HfDO1O3g00=ZS1I!s\$p,2AIg00?;S1JfEO1fDg00@PS1KfB!s`$AZS1LfEf>f=O3f@O7Q!sa/Q1JfFO1fDQ!sW%Q1LfFf?f>!sR'FQ1Df@g00C0S1MQ1Cf>g00CMS1NQ1Cg00CmS1OQ!ut$Q1O!u^%f:f6O4g00DMS1P!w_2DkS1Q!wv1!wS$S1RO1S1SO1S1TO1!s$,S1UO4Q!t>$Q!t95;f7O4Q!sI@<f8O4Q!tW1Q1QQ1S!t51V!sj>=f9!sj9R!sj1W!un$EPS1XQ!xy%YO3!s$,g00F0S1Zg00FKS1[g00FgS1\f6O2Q1[f6!t14!v%$S1]O1S1^O1S1_O1S1`O2!yE$GES1a!wl$Af6g00G_S1bg00H<S1cfIO1!sv4!u+%!|$&dO1S1eO1S1fO1S1gO1S1hO1S1iO2O3!s~'Q1\O3O2!v-$ZQ1[Q1\f0O2S1jg00IRS1kf0g00InS1l!t>'!t/&m!s6$:O1S1nO2S1oO2O2S1pg00JK!zE$g00L3!zO,O2S1qQ1LfLfEfDO3Q1GfLO1f1O5g00MRS1rg00MkS1sQ1bf>!t-$!~5$tO2f;Q1bQ1cfMO1Q1nO2f:f2O5O1!u-$FQ1<fHg00OBS1uf3O1O1fIQ!s1'O3Q1r!sL%g00PFS1vg00QCS1w!sL,3g00RSS1xQ!#3/$yO3O1!s^+Q1vQ!sT'4!sx%!sG$!#3T$O2!s-%!s+/i201apB1120!v}$pg00S5!v,,fMg00TNS1zfM!u|%f:Q!#38&NO2!uO'Ag00UfS1{Q1HfO!xe&9O1S1|O2!x-$!x%'bg00VFS1}!sj$!sP&!yt$~O2S20g00WQS21fOO1!t-&[Q1bQ!s8%g00XgS22O2!t7&!sI/!tI-!z&/Q!wg$!|3-23!zz$ZCS24!sj0!s5%Q1lQ!yO&Q!s%-!yk+25O1S26!s2%7O1S28O2S29!v+-Q1{Q1c!ss%!uw-g00[YS2:!#4h$\0S2;!uK&]GS2<!tZ$!vG+H!sA&^]S2=Q1J!sD$!tz%g00`7S2>!{#'aOS2?!sI+S2@!vO$@g00bjS2A!|Z%Zg00dJS2BQ2:Q2B!|A$efS2CfP!tE$!su,g<S2Df1O1!sm$!s0$g00hWS2Ef!tQ$S2FO3S2G!yZ'11b!yZ$1!t4%j2S2H!#9\&Z!t=%g00jLS2Ig00khS2Jf0O1Q1cfP!t&$mDS2Kf0!tV%!t_'!yD'nfg010>S2LO2S2MQ!sP&2S2NO2i221cpB01!y&%Zg011WS2O!v+&Q2C!y&+!#3}'2P!w+%2:Q1>Q1AO1Q1N!{&$134S2Q!s4%!y^-!xo+!s/+4!y/1!s5+!x}$!#79/!s$7Q1X!tE$O3O3S2Sg014RS2T!x0-U!tp9Q2Q!sb,S2VQ!sO&g015jS2Wg017BS2X!uq%L!|',!#7'4!s%8!u_2QQ1f!u&'S2YO!uK@S2ZQ!tH%!}m0!tZ-!||/!wh5!|1'18VS2[!sD22PO3g01:0S2\!{r-!s$E!#6x+J!#5l&1fK!s1+!#6s,!#6;%K!#6;2!sG85!#6\5f0!~[-HfQ!~[2Q1[Q20Q21fR!#503RO1Q!#5'&R!#5'3!sD$3!v_%R!#4]0!sA$!#4$5R!tK32:Q1CQ2;!sX%<!sn$!#3q,!s<$=Q1J!s?$!wj'!~p%Q!#3b$!s?$S2]!u%$]Q!#3]'Q!#3X+Q2CfS!}{%G!#9\'!~u%Q!~p4Q2IQ!~f,SO1Q!~a/!sm&NO2!~;-!yL&!t{$C!s,%!~%52SQ!|Y%!u#&^!sH5VQ!s<+WQ2X!sp%!|<,!{/%!wl3!sM-!wN/!ta4!w8+[!tz7!z}%R!z}P!yN'S!yN4S!yN-S!yN4S!yN-S!yN1S!yN:S!yN<!sX$<!w^&!yN+S!yN+S!yN;!s?$S2_!u%$_!yN<T!yNYT!yN2T!yN>!t{$!yq$!yN@!u#&`!yN8`!yN/S!yN7!wl3!sM-!wN/!ta4!yN1!tz3!yN%S!yNI!xD'<fNQ1uf8O1O1fO!s1+O!#5K3!sB+!#5K:!sG$9!#5K9!z^'U!z^4V!z^-V!z^4V!z^-V!z^1V!z^:V!z^<!sX$<!sn$!z^-V!z^+V!z^;!s?$S2a!u%$a!z^<W!z^YW!z^2W!z^>!t{$C!s,%!z^>!u#&b!z^8b!z^/V!z^7V!z^4V!z^-V!z^1!ta-!z^1!tz3!z^%V!z^N!y:'W!y:-W!y:4W!y:-W!y:1W!y::W!y:<!sX$<!wJ&!y:+W!y:+W!y:;!s?$S2c!u%$c!y:<X!y:YX!y:2X!y:>!t{$!y]$!y:@!u#&d!y:8d!y:/W!y:7W!y:4W!y:-W!y:1!ta-!y:1!tz3!y:%W!y:G!xB'<fRQ1uf<O1O1fS!s1+O!#4p3!sB+!#4p:!sG$=!#4p;!zJ%Y!zJ-Y!zJ4Z!zJ-Z!zJ1Z!zJ:Z!zJ<!sX$<!sn$!zJ-Z!zJ+Z!zJ;!s?$S2e!u%$e!zJ<[!zJY[!zJ2[!zJ>!t{$C!s,%!zJ>!u#&f!zJ8f!zJ/Z!zJ7Z!zJ4Z!zJ-Z!zJ1!ta-!zJ1!tz3!zJ%Z!zJL!xr'[!xr-[!xr1[!xr:[!xr<!sX$<!w&&!xr+[!xr+[!xr;!s?$S2g!v/$g!xr<\!xrY\!xr2\!xr>!t{$!y=$!xr@!u#&h!xr8h!xr/[!xr7[!xr4[!xr-[!xr1!ta-!xr1!tz3!xr%[!xrE!x@'<fVQ1uf@O1O1fW!s1+O!#4<3!sB+!#4<:!sG$A!#4<>1Hf]!z&-]!z&1^!z&:^!z&<!sX$<f^!z&1^!z&+^!z&;!s?$S2i!w?$i!z&<_!z&Y_!z&2_!z&>!t{$C!s,%!z&>!u#&j!z&8j!z&/^!z&7^!z&4^!z&-^!z&1!ta-!z&1!tz3!z&%^!z&J!xR$_!xR:_!xR<!sX$<!vb&!xR+_!xR+_!xR;!s?$S2k!ug$k!xR<`!xRY`!xR2`!xR>!t{$!xu$!xR@!u#&l!xR8l!xR/_!xR7_!xR4_!xR-_!xR1!ta-!xR1!tz3!xR%_!xRC!x>'<fZQ1ufDO1O1f[!s1+O!#3T3!sB+!#3T:!sG$E!#3T;24fa!yb:b!yb<b!yb%b!yb1b!yb+b!yb;!s?$S2m!vw$m!yb<c!ybYc!yb2c!yb>!t{$C!s,%!yb>!u#&n!yb8n!yb/b!yb7b!yb4b!yb-b!yb1!ta-!yb1!tz3!yb%b!ybK!x>'c!x><!vW$<!vN&!x>+c!x>+c!x>;!s?$S2o!uS$o!x><d!x>Yd!x>2d!x>>!t{$!xa$!x>@!u#&p!x>8p!x>/c!x>7c!x>4c!x>-c!x>1!ta-!x>1!tz3!x>%c!x>A!x<'<f^Q1ufH!~x$_!s1+O!~x4!sB+!~x;!sG$I!~x:!yN-e!yN<f!yN%f!yN1f!yN+f!yN;!s?$S2q!vc$q!yN<g!yNYg!yN2g!yN>!t{$C!s,%!yN>!u#&r!yN8r!yN/f!yN7f!yN4f!yN-f!yN1!ta-!yN1!tz3!yN%f!yNE!ww+!v8$<!v/&!ww+g!ww+g!ww;!s?$S2s!u4$s!ww<h!wwYh!ww2h!ww>!t{$!xB$!ww@!u#&t!ww8t!ww/g!ww7g!ww4g!ww-g!ww1!ta-!ww1!tz3!ww%g!ww?Q!~E+bQ1ufL!~E$c!s1+!~E5!sB+!~E;!sG$M!~E9!y/+i!y/%i!y/1j!y/+j!y/;!s?$S2u!vD$u!y/<k!y/Yk!y/2k!y/>!t{$C!s,%!y/>!u#&v!y/8v!y//j!y/7j!y/4j!y/-j!y/1!ta-!y/1!tz3!y/%j!y/D!w\$k!w\+k!w\;!s?$S2w!tq$w!w\<l!w\Yl!w\2l!w\>!t{$!x#$!w\@!u#&x!w\8x!w\/k!w\7k!w\4k!w\-k!w\1!ta-!w\1!tz3!w\%k!w\=Q!}c+fQ1ufP!}c$g!s1+!}c5!sB+!}c;!sG$Q!}c9!xl%m!xl+m!xl;n!vk%y!v%$y!xl<o!xlYo!xl2o!xl>n!vp%n!xlB!u#&z!xl8z!xl/n!xl7n!xl4n!xl-n!xl1!ta-!xl1!tz3!xl%n!xlA!w?1o!u>%{!tT${!w?<p!w?Yp!w?2p!w?>!wk$!wb$!w?@!u#&|!w?8|!w?/o!w?7o!w?4o!w?-o!w?1!ta-!w?1!tz3!w?%o!w?;Q!}'+jQ1ufT!}'$k!s1+!}'5!sB+!}';!sG$U!}'9!xO1q!vN%}!ud$}!xO<s!xOYs!xO2s!xO>r!vS%r!xOBr!u#%~!xO8~!xO/r!xO7r!xO4r!xO-r!xO1!ta-!xO1!tz3!xO%r!xO?!vn1t!vnYt!vn2t!vn>!wB$!w9$!vn@s!vn$30!vn7!s<+!vn$s!vn7s!vn4s!vn-s!vn1!ta-!vn1!tz3!vn%s!vn9Q!|=+nQ1ufX!|=$o!s1+!|=5!sB+!|=;!sG$Y!|=:!w~0v!w~Yw!w~2w!w~>v!v&%v!w~Bv!w~%1!w~81!w~/v!w~7v!w~4v!w~-v!w~1!ta-!w~1!tz3!w~%v!w~=!vFBx!vF2x!vF>!vr$!vi$!vF@w!vF%2!vF82!vF/w!vF7w!vF4w!vF-w!vF1!ta-!vF1!tz3!vF%w!vF7Q!{D+rQ1uf\!{D$s!s1+!{D5!sB+!{D;!sG$]!{D:!wVAz!wV2z!wV>!sR$!sI$!wV@z!wV%3!wV83!wV/z!wV7z!wV4z!wV-z!wV1!ta-!wV1!tz3!wV%z!wV7g01;Lp,!$T+%!$J;L!s%DQ!s%:!sA>!s%5!$Na$34O1S3!s2$!s$5S36!s1,7!sJ9!s$GS38Q!$W-'O2S39g01<Z!v9/!$WL/4!s%g!uq=36O1S3:!u-E!s$AS3;O2S3<fh!#aX&Gf}O1Q1Hf}!{S%!|0@p+01@!|31!s9&!|60!~3,yQ1u!#dG$fz!s1+!~35!sB+!~3;!sG$d!~374!t{@B!t{5B!t{+!s]31!s]+C!s]%1!s]-C!tK%[Q!$Vc$1!}O+!u^$}Q1u!#[^$f~!s1+!u^5!sB+!u^;!sG$h!#4k9!ty-3!ty+E!ty%3!ty-E!ty14O1O2f@!s`&5!s`+G!s`%5O1O3S3=f1O2!#GT+DQ3=O1S3>Q1bQ3>Q2E!s7$O2O3g01=hS3?!w?$b!ss&H!{m8!}[1S3@O2S3AO2!z;&2X!sa'3A!s~$>B!tM$!$ll&p+01IO1!sK$Q1Kp+01FO1Q1L!s?$!x;$p+01AO3S3!s0$DfrO8g01?mQ2BQ3BO2g01@IS3CQ1DQ1MQ1!v?$A!$jh;|fx!$kw%S3D!sL<}fy!sL+E!sL<~fzO4S3FQ1VO4S3G!sO;p+01@f{O4S3HQ1WO4S3IQ!$k`+S3JO3Q1DQ2:!se03H!t#&Kf0O3i232LA!}5$3g01@gS3L!ud+3JQ3Gg01AES3M!sn&3G!vY&!s6+Q3JO3S3Ng01A_S3OQ1[Q1\fwO2S3PQ1[fwQ1`O2Q!$lB%CQ3DQ3GO3!s7-E!s73G!s73I!s7$g01B<S3Q!#>D'!t/%x!t/%!tI+oO2S3RQ1kfoQ1o!tI/!u|,F!$pm%!vt7Af|O4S3S!vG&T!tX/!vf0UO4Q!sE13TQ!sV:!t//Bf}O4S3U!w}$!sW%!uK/!u1$p!u1$g01BYS3V!{`%fz!|H,NO1Q!$o9$S3W!sE,\O3S3X!t~7S!uh>Cf~O4S3Y!uh&Z!uh9U!zz&[Q!sH13ZQ!sY:!t2/D!zo$O4S3\!un&Z!un2WQ3V!#@U+!u]%!$`k%[!uo,O!#4-$=!#<M$]!#<4J!#=k>S3^O2O2S3_!#Aj&!#=0RQ!s%R^!t[=!s$IS3`!v@33]!#?`-O2S3a!wj-[!x7-\!xV&b!xV9Y!xV&cQ!sH13bQ!sY:!xV/E!#3#$4S3d!xV&b!xV2_!}a&!xS+P!x:%e!xV0P!xV%>!sB%fQ3^!#3K/c!u#-d!uF&g!uF9\!}`&!sE03gQ!sV:!uC/F!}e$O4S3h!uC&g!uC0S3iQ!u-2Q!u-%?!u-%j!u-$p,7INF_IMGp+01MO1p-0Q3M!tx4h!}Z>H!|S$O4!ub&k!u2D!t:$C!%#/&3kO3S3l!uw-k!s:&m!snBI!xD$O4S3n!uz&k!uz&S3oO2S3pO2Q3MQ3lQ3pg01C5S3qQ3mQ3oQ3?!t9%O2!#:4$i241XpB2124S3ri252H6pB0125i262H5!s2$6f0O5i272H4!s6$7Q3a!yI&!{\+!yI&s!s;$f!{_/Q3iQ!s>&j!s>1r!t8%!t2,!t+%f7O6S3ti282H3!s9$8Q3XQ3t!s2%fsO6i292H!#E|$9i2:2H1!s2$:fnO5i2;2H0!s6$;i2<1H!s1$<fpO5Q3NeO3O5!wO$fqO6!#<3/CO3Q3LQ1CQ2<p+01KO1!#?R+D!sH&S3uQ3KQ!#<n+K!sT,!#<s+KQ3u!st'!sd,!s>$q!sJ+!yV%3!s60CO3f0O3O5O3O5!st,!tU$!te-3u!%'o$1CO!#BH3L!#BH$K!#BH%!#BW%Lp!~i'!tZ$GQ3Tfuf0O<Q1!#j\'g01DlS3vQ3TO1S3wQ1bQ3wg01FES3x!s<&yO2S3!#lz%!#7@%5O1Q3y!#5K%z!#5K0!#Hm%!#Ef%3v!|k-U!|H&{O1S3|!t;$|Q3xQ!s7%}O2S3~!t65}!t6&~!t61!#I:'p!#E<$u!#gJ$!ux$!s4+O!#I@2!sE0!#IC9!sJ+r!#IF9!uR,3bO1S40Q1bQ40!uA$b!#H:$!u;3xQ3gO1S4!#<:+3v!s9$Q!s9%!uP4!sb0!#4N/VO4S42O1S43!ss/42O1Q!s9%!}%-!vC/LQ1ufu!vC'M!s4+!vC8!sE+!vC>!sJ$v!vC9!us2kO!up0!uG,n!uG&4!sO%44O!v-2g01G^S4!}y$Up+01N!tI&!#6$6!{v$FO4S46!s~&7f9!|f%2Bg01I9S48Q47!#KS'!sx-O3O3Q!#K71M!#Ir23n!%7|746!#=H$49!#JK>!}U$GO4S4:!tl&;!sU?!to$HO4S4<!#8E$!#Jz,4=O3S4>!#J}54<!t&&?g01JSS4@Q1Cg01K1S4Ag01KHS4BQ1Cf0!vz$KhS4CQ!s%$g01LGS4DO1O1S4EO1S4FO2f0O3O!#7<$3Q3!sK$fS4Gg01MES4HQ!ss$!v_%2S4I!s6%Q4=O2O2S4JQ4G!tp&4?Q!tZ$Q4Af0Q4FO2!w-,N!u~&!v^54:!vx&K!sI'?!vR?Mp+01IO4S4L!vR5MO3S4N!#;L$=1n!uJ$=g01M\S4O!#[Z'ZQ39Q3<O2S4Pg01NoS4QQ1FQ4G!vE$!ue'NO2S4RO1S4SQ4AQ4HQ4R!sG$FO1S4TO2S4U!u\$S4VO!%:T%Q1bg01OZS4WQ!sb%X!|4'O2S4Yg01P:S4ZQ1\g01PWS4!|?$!sL&6O1S4\O2S4]Q2P!v~%^O3g01Q4S4_Q4G!t1$FQ4GO1Q4!#KZ%O1!u0$Gg01QY!tU&4Wf1!sI$!#YW%!sZ$f1f0!st$R6!s1$2O3i2>1y!vE$>i2?1x!s1$?S4`Q4SQ!t}$RYS4a!t/%!tK$A!uy$W!tL$AQ1bf0!uW/b!sg'cg01S>S4d!vS$XQ!#W;$4XO2S4eO<Q4VQ4^g01SbS4f!t,&!t0+1Ag01THS4g!t8&!t;&AQ!vX$Q4[!u6&2i2@1m!tB$@!x[%S4hg01ThS4iQ4UQ4]Q!t,:UO!t&-bg01Uo!ty&4eQ4TQ4\!u&'\O2OBQ4FQ2P!s9&!wb$BO<g01VRS4j!xY$Q1[!tj$X!}+$W7S4k!tz%!xO$W!yn,OO2S4lO1S4m!t'$!su$S4n!#HJ%ZQ1!s_%!s7$F!ul-nO2S4oQ4n!%AM$ZQ1[Q4nQ1\!sO,oQ1\O3O2O2!vI+!tM3PO2O1S4p!tJ,O2!v1%WYS4qQ1mQ28O2S4r!tW&1mO2S4s!uV&28O2!s?&29O!%?B/S4t!sK&!sY%ug01XAS4vg01X]S4w!t&%f1O3pB0000i2A2Ha!x#$AS4xQ4uQ4v!t6'!t'/!sF$yg01YAS4zQ!#Hw$\O!$F{&!tB%!s;'!s8,|O2S4{!s4'{!sI&!$_S&!u31Q!uq%1!w'$|Q!uf+1n!uf+1o!uf3}!u%&!uQ%1n!uQ,!uK'~!uK0!sh012AS50Q4z!#H>%_!uF2!s;'O2Q!u;0!s>$a!u;8p-!s%,!{S+Q1Ng01Z2S51g01Z^S52g01[JS53!xf%\3S54!s1&\!s-%]=!~1'55g01][S56!yw$FO2S57O3S58Q!s9&DO2S59O3g01^DS5:O2S5;Q1NQ51Q5;Q1XQ51O1O3O3Q1>!s2$g01_0S5<!t:%_NS5=Q1Af2O2S5>f1Q!s@+lS5?Q1AO1f3Q!sJ%3O2S5@O4O4g01`JS5A!sF$g01`hS5Bg01aLS5C!s;'b7S5Dg01bVS5EQ5Eg01c6S5Fg01cVS5GQ!sQ&Q5DQ!sG$Q!sB$d:S5H!sB;^S5I!sB7f5O6S5Jg01eBS5K!se:efS5L!uU%fQS5M!wg$4!w4+Ng01g4S5Og01g[S5P!sQ%h>S5QQ1AQ!sW&5O2S5Rg01haS5S!#4U&S5TO3Q!s6%2PO2S5UO3S5V!vK$iDS5WO7O7Q!uQ9Q!u%9Q!t|$Q5Vg01idS5X!t-&1!t>$YO4Q5WO7Q!v1:6O6S5Z!tD$1xQ5EO1Q5B!tLVYQ5XQ5R!t<&S5[!suD!xI8!uqY!vn%ZO2S5\!tV$!wJ$34O2S5]!ta+^!uz;7O6S5_!w>[!tK$3`O2S5`!tK$!t@,a!t@;8O6S5b!w<1!t3@!yq%R!xI'!#=f'5cO3S5dQ5OQ5N!tF&O8O8O8g01j!sy-!~u$eg01jmf0f2Q3?g01k_S5fg01l?S5g!#:B$!s6%_f0f2O2Q5gO3dg01mK!yh%f1O3O4S5hi2B4__ffpB212Bi2C8__varmap!s8$Ci2D5__wit!s5$Di2E4__x!#V0$Ei2F4__x!#VJ$Fi2G4__x!#F^$Gi2H4__p!sP%Hi2I4__p!sP%Ii2J4__p!sP%Ji2K4__p!#Xm$K!#6W9aQ1Zf!%WW&1!#<[$f0!#=l,5i!#=B,5i!|D$f4!#<a$[!uh%!#>4'[Q2Zf!yk$jf7!s[+3`!s:%kf8O2O2S5l!#E@'f3!wq,f4O3!#8X/!#9\+E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!$to+!#9U'2K!%I-$S5m!#Q$0[Q5m!#ab%!uo$7!#j2$5n!#@H&!#?Z3XO2O1S5o!#?Z0!t8'f7Q5of8f9fIO:i2L7__arith!xK$Li2M7__sat49!s7$Mi2N!s7%50!s7$Ni2O!s7&1!s7$Oi2P!s7&2!s7$Pi2Q!s7&3!s7$Qi2R!s7&4!s7$Ri2S3z48!s3$Si2T3H!s3&Ti2U4cstr!s4$UO!sV%<!#JN,IO1!#J>&IQ4TO2Q4F!#w4%mjS5p!sN$S!#M=+!#Lh+L!#O/$5q!#MN$f0!#MF+O!#L{&K!#MF3<!#MF$5r!s@&5q!#MF>Np+01JO4S5s!#tq$5t!#MI-5u!s/%!#Gd$!#R|-!#O2&S!#Lz$3S5v!#OE'!uF$RO2S5wQ4!#S^$!#Q^'5q!#uL$V1l!s{$V!s{'Y!sJ/!t2%f0!sy-CQ4lO1S5xQ4lO2S5yQ!tk0VQ!#O%+4PQ!#Nq/DO1Q5y!#NC+!#W>%!#G%/m!#5--zQ4m!|]%{O3Q!#Mq?`!t0+!#X='?!#5|/Q5yQ5{!#K-7Q!#L0-4hQ4iQ5xQ5zQ!#Mi:4cQ4dQ4lQ4m!#KE&mO2S5|O<S5}!s?&5|OBO<Q4j!vO&~!#DK%!sQ$60Q!#K?/p!tw-4pO2S6!#3y,!sO$!s7%!#K/,61O2S62Q61!#4k,61!#K/-62!#K/DQ!~S$6!#4S,Q6!sX%1AQ4rQ4tQ4xQ4yQ!#IH']!#IH6]!#G$4H!#GU-!#I=2|Q4}Q4~Q!#H%-`!#H%6`!#H%9b!#H%OQ51Q52Q53Q1AQ54!s+$5!#GA&EO2S64O3Q59O3Q5:O2S65!s[&65!#GA6!#Fz$!s+'!#F{+!s</@f3!sA'O4S66f2!s5,O4f1!s4,Q!#GE%!#A\iJ!#?,ARQ5OQ5PQ!#?9+!#F]'Q!#X+$67!}6$68Q5cO3Q68O3S69!#?@&!#AYX69Q5XQ!#Ea,!#EFH!#DOm!#DD,1dO2S6:!#C&&6;Q!#D%\`Q5XQ!sr-<Q!#C[Oc!wT$R!#C=,Q5eQ5!#<E$B!#B#$!#Av$!#An$!#Af$!#A^$!#AV$!#AN$!#AF$!#A>L0!#A>%2!#@+,2O2S6=!#3U-=!#AB/!#A8,!sQ$>!%tH$!#A8&!s:$?f7O!s/$@!#850f2!#A13!#A'Xb!#A'$!#uN$6A!#A'26A!#A'$!#@v=Y!#5I$B!#5I-B!uX$6B!t3,f7f8fJO!#@]$L!#@c$!#@X$!#@M$!#@B$!#@7$!#@+$!#?}$!#?v$!#?n;DO1Q5wO3Q!#?Y%!s9&!#?^45s!#?^$6C!#>$%1Y!#?g+!#?9$r!#?\3L!#j5-6C!#?Y>Op+01KO4S6D!#ey2!#?S0!$2l%p+01FO2S6EQ1[!s3$!$4=15rQ5q!#|{-5q!s73t!s7%!#~u&Q!sr+G!$4$1}O2S6FQ1kf}!$4$:5s!#~b16D!vO&!$5H/6GQ!s71!v'8Pp+01LO4S6!$8Q$!sZ%!tv,!tY$~!tY%!$3K&p!#tN$!zV'\!$3N+6I!sH0\O3S6J!tP66H!$$u=Qp+01MO4S6K!uN&L!uN0LQ!s71!sk8Rp+01NO4S6M!uN&L!uN0I!$305!%@\%!}%-]!}%%K!}%%NQ!$2D%6O!~Z+!sa36N!$0Q16P!uv7K!x13M!ua&Q!ua0QQ!s71!ua8Sp+01OO4S6R!ua&Q!ua0O!$0;2^!uE%S!ua0^!ua%L!sB%T!$0;1!tw0!u01R!u0&U!u00UQ!s71!u08Tp+01PO4S6V!u0&U!u0-S6WQ!ts2!%Bv%M!ts%X!ts%!x7-!yU$!x2'!s3$Q1VO2S6Y!x%+Z!x%+!sS-6Y!w|3[!ur7V!zt>U!su%4S6!$5r%6]!v/0]Q!s71!sk8Vp+01RO4S6^!v/&]!x90Z!x9+!sO%2S6_!uc,R!uc&`!x'<\!x'3^!tz&a!tz0aQ!s71!tz8Wp+01SO4!tw&a!x$0bQ!tg/S!tg&c!$4y5^!$4y:!t:/Xp+01T!$47&!sI8Y!wK$!$53&6d!uG0dQ6dO3S6e!uJB!vu$V!uJ+d!$4T&6fO2Q3qQ6eQ6f!$4A%6d!$4A$pB2124S6gi2W2H8pB012Wi2X2H7!s2$X!$3-+Q6[!$44'!x/+h!z?$`!#=e/6bQ!s>&c!s>1g!t,%!t#3f@O6S6i!s3$!$4L3Q6P!$5R2!~`&j!t1$T!t11WQ!s>&X!s>1!t+:fEO6S6k!s3$8Q6JQ!s2'p+01BO!$7B$9!s+$:f|!s\&;!s+$<f~!$39'!#Sy&!#>''!#>r+!#Sl%eQ5yf0O6!#??%5vg01n!x9$!#UZ%!#T/2g01neS6lQ4lQ5x!~G%4mQ5zO2!#SY+6lQ4WQ1[g01o?!#Qw'!#Re%5}O<Q5~Q60!#Ow8[!#Ow6!%UN$!#Ow4]!#OwM^!#Ow6^O!#Ow8`!t#91A!#O#&!#N{+=Q1Af!xi$m!#N:+!#MJBXQ5d!#L''!#Hp>!tA$[f0Q4b!tZ$12Ef0!#EW/WO2O1O!#^E$Li2Y!#^x%!#]a$Y!s+$!#EA@!#E/'O4O6!#[I'Q4NO3g01oa!x}0M!sK%V!yL-!$+8%;!#Zv,J!$+9$4>!y{%!$+m%>O2g020?!$0V'4=O3O6p+01Of}!$<v'4;g020^p!$Gl%3S6neQ6n!v$$s!#5T%IQ1tO2p!#Dg$!#:h&XO!&<:$p+01Ef0O5S6oQ1!#K-&!s_%J!s_$S6p!#e]$kf1Q1bQ6pp+01G!#8a%!sY-!t$&Y!t$&S6q!xY%r!sa,qQ1P!&2,$6s!sg1!$5r$A!tt&\!$6/$Z!#Fo&!tO/!sI%!sf'!sh$g022:S6t!$]_$Z!|]$23WS6u!u01u!#re$6v!#8s$w!u:2p+01Kf!s8$kf2!t9&KQ1V!ub<Z!ub+x!#NC$y!sa'!sG/!&<$1dO1S6zO1S6{!$Lx%6|!t02g024mS6}!t[+g026GS6~!sL%!#P1$u!ty,!uH&70!sn%f0!x60K!x6%71!uR/Q7!$\M$!tH&3q!uz,Lf3!sN%3!sg&L!uz?[!uz'72f3O2S73!sa'!sG-!uX4Q6}!t4,!uN3!s?,!uN&!#Re$!#6^0!#5g6^!#5g6^!#5g9`!#5gMa!#5g6a!#5g9c!sS&S75!#^c9!}V$!#^c:7!s/'!#^c$!#9}$O2S76Q59O3S77O3S78!#^n$79!sf&79!#^n+S7:!#^q4!#~x'Q5@f4!#72%4O2S7;O4!#^JE!#ZAV!#v71tO2O3S7<Q5X!#v/+!siBNg027aS7=!st&7<!#\9%25O2S7>O3!#^]+!#]jp^Q5Z!#]2=aQ5_!tDH!sf:b!uoA7>Q!$#3+`O2!u\6!wXWR!wB0S7?!wECQ!w@+!x6,VO2S7@!w@-!#{;$!#^~Li2Z4__x!#y4$Z!s+$!#_40!|79!#4#%f0!#5#%A!#8,/7Af2!#3l/5jf5!#3]$5kf6!#3i%f8Q1[f4!vr%!#3z%f3f4!so%4!#y-%!uX$B!~z3!#_#?Z!#_,4!#_#%\p!#O}-!#3',2KfQ!~9%C!#_427C!#M[%!sS'!sj$f;p+01Tf8fKp+01JO:!#@Y$!#@NK<O3i2[2H!$?p$[!$s7$!vK$!#:Y,6xQ!#=5=G!#=53G!#;z2G!#=50Q6tf2O1Q!#:=&!s{&!#8w,72!t@?H!t@4H!#:@2H!t@53O1Q7!#dn0p+01M!xY/!s7$!x\&DO!#:~8\!#:~'E!#6,$F!sd'!sG-6|O2S7GO!#;%2!t:+!#;%2!s?,!#;%%!#<w%!#=Q$!t2-7E!v9,3M!u>,N!{B%kf5!u>&N!u>&I!u>:]!u>+J!sa/!sD-!u;%K!t^%L!u>0!sW+!u>3!s?,!u>&MO2S7N!#?8$7LQ7N!#=ME`!#=M6`!#=M9b!#=MMc!#=M6c!#=M9!%`|&S7O!#L95!#L<5!#<F,!#sXK!#<4e!x2$PO3S7Q!#7s1R!#7sL7Q!su&6sO2S7S!#<57!t{9!t5O!u++!yr%T!t5-S7U!#9%H!#8L5!uy$Vf1O2S7W!#8O+V!#3L,!sT'!&ai%!zZ$X!#4S&f!#Eh+!#7z4f0f=!y%,f8!#YY%!#6cO!#l3%!#6_-1rQ6J!#4s-I!#482I!#4s44O1Q!~y%!#5n5J!#5n3J!~s3J!sy55O1Q7MO!#5l0O!#sW$kf6!s_&O!#3T%Y!#3T9^!#3T'Z!sa/!sD-!x`%[O!#5i2!sT+!#3Q2!s?,!#3Q%\O!#5i,!uo/K!uo4K!u63K!uo0!se1L!se4L!$8`$kf7!#L`'!#:-2!sN$Qf!$N]$f8Q6!v8;`!v8+]!sT,!sD0!v8%^!v84!t&,!v82!s?,!v8&_!tj%S7`f0!uQ0N!uQ4Of:!sd%:!xH+!#9F7Tf;!sN%;!sN&T!xp&a!u^:c!u^+b!sa/!sD-!u^%c!tx%d!ua0!sW+!ua3!s?,v!uZ'e!#9C%dQ7eQ!#ML:64!$,4+76O3S7f!$,%&7g!#M9&g!#MB,!#N31!#N&$TO2S7h!s:&7fQ59O3!sm+i!sd'iQ7:!#wT+!#8^7@O4S7j!#8\w!$%~$!%=j%2S7k!#8S1l!#8SMkQ!#8H9!t~8g028HS7m!u'U7kQ5O!$,Z+S7nO6!#NlZ!t6F!#;w1iO2!u[+Q7n!u^-7U!#L$RQ!#KT0f2!#KI-f!#FE-FQ1Af3!}F$Q3Q!#?0&!#lm$A!#K/$2Q!&w9/4!$8C%!|x+f3!#:[$!#Kc0!#:X3!#K`=f0!#4e$<!}M&dO1f1f2p+01J!#bs%L!#:L+i2\2N!#NM$\!$a9$n200100001012!s/$0!$Yr$<!#:x&6tf6O1Q7\O!#9W&7!#4,&Q6u!#6V+!~-%Q7`f0Q6tf8O1!#4,/Rf9!sP%9Q6`!~V%o!#3{5a!#3{%!sT,!sA0!v9'S7p!#3u/!t&,~!sE%q!tp,!sB,!#6[%rO2S7sO2S7tQ3MQ7pQ7sQ3qQ7qQ7r!#FLEd!#Dv'uQ!#FO-d!#FO9fO!#FO6S7v!#FR8g!t,+wQ!#FU-g!#FU9i!t,:xQ!#FR5!#k^-!$8#~!$8#$!}^%!$Rs'!#dS-!&ri1Q!%3v9g!%2n,7yO1!s$;S7zO2S7{Q7SO3!$X;/!#X~C!#6++{!tz-eO1S7|!#3_,!$W#_1!''U7!&uq1!s;2h!ud=!ul,}O2S7~!$Z|080!ujN~Q5!#I'-!#J<D!t+J!um;!up5QQ!xG1S8!u\382O2S8!#\|-!#s-E!#3a,7zQ6sO2f0!~h%0!s:&7!#i&'!sO$7}!sG1}!$ny$!sI2!#8\'!tc%4!#K#0f0fAf8O2!#JoRQ7qe!$8&,!#Ju$7_Q3MQ7oQ!#4V/M!#4V$!$yl$!sV/!#7q,211000!s'$!#7s+!sFf1!sF;!s+$?Q1AQ!#sl,p+01J!#r82J!#n%2!#sE,!#4~$Y!#me:!sp+!#E&%!#r>&!wG-?!#=O&j!x6%29O2S85O2S86Q1s!#oz&Q6xp+01Gg028lS87f1O1O5S88Q3CQ1Ag02:ES89f2!'-S%!$rD'!yj'!%AsQ!%WEDS8:!#RY$8:O2S8!#GL$Q8;Q3`O2O2i2]1z!w'$]g02:bS8<!#?r%!#J<'Q6s!$:o$8=O1!#@++bg02;CS8>Q6sQ89f3!#@P%Q1{!s2+!$D-&g02;`S8?!s?&!$R>&sO2S8@!uq'\Q1{f4!s<&A!tv&!#Ve$!wQ'g02<GS8B!sM&Q1k!tk&!|V%!s4%{f5!sk&CO2Q1[Q8C!sI$!sk/nS8D!sM&Q8=!u^&89f6!s~&\!u0-=TS8E!s@'!sS+1{f7!~[%7!sR'Q89!s:&!sG&8!s3+8!#A}&!&IW+!v|'1|!v|&FO1S8G!s<'!#M@+bQ8>Q1|Q89!s</!{-$Q75!w',Q8?!sG2!$uu&|O2S8H!w-/!#C[+!sD&I!w6&I!#>0/Q8B!sP2!sy$!u$$2S8J!w<&1|Q7O!w2%7O!w20Q8D!sg&!&@`'8F!w5+!sA&!#@U&!w=-Q8E!sC3!s^+!u4+!#@^'8K!#@X,!wS,!sM2!sb0h!s;-8<!#B-%!#A#&Q!wM,!s>$j!wM3!s<,!wM%!#Bp'!s:,!w\0!sB0Q!wQ3!sD$k!uC+LO2S8M!wT$L!wT5!sS0Q!wI/!sq+l!sq+N!{g&N!w[5!sP0!w[1!sA$m!w[:!sC1!w[0!sA$n!s^+!s5'!wX0!sJ2!s_-o!u++OQ1Af5Q3?g02>:S8Pg02>`S8Q!{3'!vb$eS8RO1!#7:-!sA%f=Q!s?+[Q1\!#YA,!sF%EQ3?Q8PQ!sv%!#4c%8@e!sZ/@!sZ%@!sE'!#I2<!#H7,1!#V`/g02?AS8S!#}&3TO1S8TO2S8U!sB'8Q76!#V-$!#VU'9!s9$!#V?$8VO2!#VA%!sv+!#Vk'57Q64O3O3S8WQ!sP%!$]TX>!$]T-!$]`/8X!$]T$!sd866!sR1Y!#~R{Y!$Zl,QQ!$]H%8Z!#H]G8ZQ7=Q7S!#WXJ!s=;!#WjWS!#Wj/!#Wg-!s]?68!#W9'g02?m!sq'RO3Q8Z!#H%+8!$#-Z!w3E68!v{H68Q7=g02@!$b@$!#Hp$mO2Q13Q27O1O3S8[O!#m<J!#LdE!#@Z$!$`l$!#ZQ&8\O3S8]!x|I]Q7=Q5`!#Io,!#Zk_Q1\!$5i,!#3X%=!#Z[,!#Ak'Q8>Q6sf2!$_H%!#5q&!sl+!#z<'!#E7$^O!#J@&!#CM$3!uq&_!sM$Q8_!#CM%!sm%!s+2!#Zp3fGfPfHf6fMfO!#Zb&!#Ji:i2^3H1!$?Z$^!s+$;!s+$6i2_3H1!$x0$_i2`2r!$@d$`i2a2q!s2%ai2b3H1!#oe$bi2c3H1!#L%$ci2d3H1!sM%d!sk'e2H!$_[$ei2f2r!t'%fi2g2q!s2%g!s+$W!s+$!%XR$5!t\%!s+$7i2h1!$xV$hi2i1q!s1$i!s+$!$B@$!t+%!$%&$!u>%<g02A3f!${;$g02AS!s2$!#wR4!#50$!$DcI!#4Q$U!zC+!yf9!#>:%2PO2f!uV%LO3O6!xX%g02B<Q87f2!$'X$k!s2&g02COO2O2S8`eQ8`f4Q87f3O1!%$9/p+01M!s?&!sd+3O1Q!$$427E!sL8!$#o3!sL7!#kA1!sI8!#kK%!su0p+01NQ87!%uv$!sT&4O1Q!$#a27J!sL8K!tk7!sL3!tk6!sI4!tk+Q3Q!$@A&p+01OQ87f5!sT-5O1Q!#tx%!#`MD!#IR+!#`J,b!#`J9!#Gw&!$#sFe!t#2!s;'!t#/8K!~d2-!$upH!#?k'64!#oe$8aO3S8b!#?`%c!#?^&c!s_3!#?g-!#@L&!sY$d!sY'd!#?p-!#?t;8Xf3Q8Y!#?Y$!#?8$m!#?80e!#?6y!#?0$8O2S8f!#;4R!#9n%8fQ7@O3S8g!#9A'S8h!#=#v!#;4$!tq+S8i!ttH!#;%+S8j!$@5q!$ylA8g!$?-+3^O2S8k!u3+l!$vy_8f!so+m!$yL~!$yL>7>!tR+n!$yAb!sr-o!$yA3!%>H89O6S8p!#@E$!$y6fi2j4__p!$];$j!#3C<ZQ1[f1f2O2S8qQ!$/;+!#_b+!#@<%!#@X+!#@0$S8r!#7`$f5Q1[Q7B!$hf%!sW&3`f3O2S8s!$Ae&!#83&2Z!s?%t!#O-$ZQ8sf9!sw%uf;!#A-7!#A47!$AZ4!s+$K!s+$jf0Q3QQ1!#s6,!&o7%U!#K'$v!$A\28v!$A\%!$RI&X!uy$!sM3!$h}$XO2Q87f>!$B&$X!t0,f8f;fGfOO<!#>D$!s+$!#fVH3Qe!wr$!$2G/[Q7Z!#:a7[!#<$6!sL3!#<$5!sI4!#<$+!#va4_O!$'^%8wQ87f6!sb-6O1!sN1!#e^6!s[7!tb6!sI4!tb&!#=b,Q7]Q87f7!sP-7O1Q!$/`%!#=`;7uQ!#v:17wQ7x!#<08!#;X4!#<9'7hQ77O3S8x!#;[%!#TAS!#S[$>O4S8yO4f3Q!#;K{!#qc$>Q7PO3S8z!#;NY7>Q7TO3S8{!#9f,|!#7;B!#:0r8n!ucJ!%4m'34O1S8}O2S8~!#x,$!#:C'O7S90!t8<oQ5JO!%R\c!#ze,3@O2!#zp<!s%$25O1S9!#lN292O2O3S9!u4%~!#9@&94!ti,Z!#8va!#8S6Q7V!$N;-f0!$6s$95!|q$!#8;&Q6>!#3%$f2f3O2!#8B,6?f!sQ%!#3H$3@Q92O2S96f4O2f8!#8#X!#7m4i!#7m$!'RA%!#7C,87f@!sB+!sS,f8f=fQfR!%1{/!#78_!#5-$!#492!#5-5!sI4v!#5y88!sN-8!sq9!sI4v!#5w2!sq%9!sN-9!sq,!#LYD!#k\&S97Q!#L\-!'&5$!#L\4h!#L\7S98!#L_8!#kO&S99Q!#Lb-i!t,5!s>$k!t,::!#@Q0!$M]8!#7#/!s<16m!$My-!s2/!s41S9;!#7CZ!#Ce83O6S9<!#6~F!$$L'S9=!$aI[8i!tW;4O6S9>!t#/JO8S9?!#3RG!$_@=Zf1!#k{$8!#De11O2f3O2f5!x2'@!~W4!$^$23Q!{%&BO1!%_8$9AQ1[Q7}!s;&!~M%B!~<$?!#^7B!~8E!|w-!|O4v!|OA97Q!{Z299Q!zeB!yr\!yWI!$5b8!$/k,!$/\39BO2Q5TO3S9C!z;+D!y:-!y5n1bQ9B!$v;$9E!vz$!y#I!xp%9B!xpw!$-N'0!$-nA0!$-nA!sF0i2k1o!t=$ki2l2S!%DJ$li2m2X!%vI$mQ1rQ88O1S9Fei2n3Ha'!s?$ni2o2!s2&oQ1AQ86Q9F!vE-o!&m;-!&,t$Zp!%;G&RO3O3S9G!$#y%2Bf1Q48!%5A,!&Ql$O1O3O1S9H!#>A+2Df3O1!$4K/!s9%Q2E!#aH$O2O2S9I!t%$zp+01^f1O2O1S9J!$~e+P!$~e'MQ8wp+01Lf2O5S9Kg02DiS9!&cd$!&;?-`!#Ma$_!&;?%]O!&24&`p!%5$&XO3p+01[f6p!$WF%:!u,%g02FTS9MQ2D!#Jj&!#L6$\Q2E!s8'[!uC&6!uC%6!#>~2!#4c,!sp%7!sp47!sp17!sp%!#td$9!%@{1!#=1%!ss'9!ss4:!ss1:!ss%!s<$S9O!ss2!s_/;!s_1;!s_%;!uF3!tO+!s\%=!s\1>!s\%>!s\3g02GoS9P!wf4i!wf%h!wf&f!wf+ip+0!xd%aO3S9Qp+01df?Q2Ig02I]S9Rp!%:y%+01ZQ1VO3S9!ze$Sf>fCf=O=Q1a!th,?!th%?!th$2DQ9SO1S9T!u3+9TQ2E!s<$!sF$!sO%O2fBf=!$WE$!#hi,[f=!{0%=!zW&[!$W/$9U!#Be0!#E3'j!#RO&9V!sa/!sD-!#G:$W!sf16}!sT,!$W+2!s?,!#j_:\f>!sJ%>!tt&\!tt&X!tt:k!tt+Y!sa/!sD-!tt%Z!tt4!sT+!tt3!s?,!#jh:]f?!sJ%?!tt&]!#[i+!#E5C20O!#jh420!x2$!#E2322O!#jhK23O!#jh423!t#5!s>$5!t#8!#^Z1!s%/Q!#M9+!#k49!$+4+CQ8TO1S9[O1S9\O2S9]Q8b!#V-'!s]=9\O1S9!%?n$9_!sG&9]Q7h!#kJ+9`!sh&!s/+!sq29^O2S9a!s:1[O2S9bQ57!so-!#X3&!s/,!t%49!#XW39]!s/'b!te1d!sP4a!sY,8U!sP-e!sz?!#Ye'78!#mo%!vS-!t3+!s/,e!s/4!#nY3!s$;!#JK8!s+/@f6!#JA,!s22!sO/=Q1Af5O2S9f!sM3>O4!sV5!s+$7;!sR01!t,B6O2S9g!sY/S9h!s5/!$0kF!#o#EG!#X;[!%/h$RO2S9iQ8ZO3S9j!#lB/!#mkF9i!#ZC'!tyC!$1#:!u8:b!s@;8p!sZ<!#MP8:O6S9k!s[R;O6S9l!s[R<O6S9m!#a5`!#Iv%|!#\:$n!#a=Y9n!$Sf;8}!#Jb0o!t8%p!#_T,q!$U>$!s$$6!#vBv9i!#vB09r!uQG9j!z'L!#slQ!x=9=O6S9sQ!#uz>8m!sc;>O6!tw^!#cw@!t@9?!t@I!#bn-!so9@O6!#c-&!#c4WZi2p4__x!#tr$pi2q4__x!%SM$q!#Q#5B012K!s+$ji2r4__p!sR%ri2s4__p!%W'$si2t4__p!%WE$ti2u4__p!%TE$u!#>JQZ!$k~$!$js-2!$Vt0[Q1bf4f6!#XS$Q1[Q7B!%pY'f8Q1af9Q1af:Q1af;Q1af<!#Cu'f2!#^r%t!${^/9tQ!|{$!s$0!$9Q,!tc$6!$y}-f6!&3Y$!#D<&f?!t/&6!#u:$!#w_26O2S9uf@O!#Dn/2Z!#;3$!&Fa$bf5!sN%w!se4!sL$xf!%p]$1[Q9!t[$S9yfE!#f~70!#g>M!%:y$p!s+$q!#V&4!s+$!#xQ%!s+$r!s+$s!s+$t!s+$u!#gz325!#g^$c!#MZ3!sK$p+01f!#x[=f!ur+1bQ1G!sw&g02K9S9zO2S9{fH!wS%H!x-${!#E[%!s^;LPS9!xf$}!s^1}!$Y;&!s^:MgS9~O2S:0!s^0:0!s^BO>S:1O2S:2!s^12Q1n!s^%g02PUS:3!sZ$!sK$2EfKO1fHQ2DfK!#OC$f!vb&!vs,f8f;fFfGfUf]f^OF!#ZDVi2v2H!&n'$v!#kN0!#L`'l!#L~&:4!#Kk-!sD-6|O2S:5O!#L~2!sT+!#L~2!s?,!#{f>m!tG+6!$P/+!sD0!tG%7!tG4!$P]+!tG2!s?,!#{K5!t%+n!tG&f!$^T$fA!sA1!#|z'!#NWD2!#NW62!#NW94!#NWM5!#NW65!#NW97!#NWI!#6v&!#lfE2!s<1>!&0I-!&0U12!#m3+!s?-S:8!#H$E|!#F,p9>!#?Y;J!s@<Z!s@<_!#G==!#B|9!$3J$!#=@K!#<p;!#<h$!x1=ZQ!%;u&!#yX$S:9Q1af3Q1af4Q1af5Q1af6Q1af7!{e+f!#sL%::!%\-/::!#;X>f9!#9N?!#96AS:;!#9#%!#6907O1Q9zO2S:<fJ!tZ%J!tZ$<!#8+;!sY$!u5$=!sY1=!#7G;!sY$~O2S:>!sY1>!sY@!#7u$?!sY1?!#7u'Q!#7p$7fJO2fJ!}:,f8fH!%O-T!#jj'!#7F16}!#4M+!#5=2!s?,!#{Z5fB!sD%B!s]4!s?,!#{F5fC!sD%C!#{<K!#5#'S:@!#5W/4!#5W96!#4V7S:A!#5Z8!#5,&S:B!#5]/7!#5]99!t,:C!#EgE!#YS&8W!#Yg$:D!s:&!s/9!#X{0S:E!#XfD>f4!#6A,!s22!#X00!sC-S:F!s5/!sT4!s+&@!sZ1G!#Xg/!sf0S:H!#}1ZZQ!#|AG!$CrD!#WU'!#R3Y9r!$DP$!#Q4p!u-E!#Z2,b!#QC?8p!#R|t8nQ9k!tD>oQ9lO7S:IO7S:J!#yr+m!#PM&S:K!#PRT!#:DGB012s!|sFZf4Q1kf3!%&q$:LO2Q8t!#4/$f4f5O2S:M!#N7$aQ!%a+$!+Bq%5kf:!#5=,5jf<!s?+=O2O2f?!#Lw:S:N!#M$E!#LtG!#Lh49!#Lh$gO1O2S:!#s}/S:PQ1[Q:O!$Nj$:!s_&p+01j!#n_$:R!sV1S!sV$R!sV&TQ1kfLQ!#r4$O!#r4$O!#qc$S:UQ!%-b$LO2fL!sG&!t$&!tf'f8fEfKfYfaO@!#:1b!#96&!#8p+!$']A:@Q!#7{1:BQ!#7-F!#6G,!#4V_!$&\-!{]~!{]R9EO2S:VO2Q!zSs:PQ:QQ:SQ:TQ!y4%9B!y4~!y4-!$+'x!t8$ki2w2D!$i^$wi2x3_!'@&%xi2y2_!we%y!%F]10!%F]2i2z2B!s2%z!sR?2!sR${2X!%jp${Q1rQ9KO1S:Wei2|3NW!s?%|!s+$[!s+$?i2}2N!&j5$}i2~2H!''^$~!s+$1Q2BQ9GQ!$+Q$9IQ9JQ:W!#Gt3!#4i2121Q1C!&+E$f0!'@H%[O1O3S:X!$,h$Q48!'-5$8Q6L!s@%Yg02Qk!$#_3]!xi%\!$#_%Z!s5%]p!&=y&Up+01XQ6QQ48f2!sD%Gf6Q3LQ2Bg02SFS:Z!t]$BQ48!'B'/]O!'Cj%g02Sb!sx$!sf%UO3S:[O3S:\O4S:]!'_z%]!u#$f2O1!'CP%!u>%2O1Q:]!'CR$!s8,!sY+O3g02U?S:^!tT,:\f2!'EE/]O1Q:[f2!'DQ'f2!s@,!'DU&f2Q:[O3f1O3O5O6O3O5g02UZS:_!tG-48Q6QO1S:`f0O4O?i301EpB0130Q1rQ:YO1S:ae!xU01CQ:XQ:a!x10!'y=/p!'&P%3S:b!$2s':`O3S:cg02V6Q2BQ!w/;^O!'Gs,W!w/%3O3S:dO4!t&&^!u0&UO1S:ef2fDQ!vO0dQ6UfBO6f1Q!ud$f2Q:e!uW$9!uR-cO1S:fe!{%3:bQ:f!z]1!#K4$!#MP$H!uS&p+01!#Yv$!s0$Q29!#=I$!$4Y&\!sG&!#a5$aQ2HQ1C!s%$Z!{S2!'ti%!t,$3vf0!t&%A!t&+AQ1b!s?&Q3xf0!#<-$g!#Ly$!u-%!t1+2BQ2B!t1&!wS-!t1,!t4$2D!t4:!s?%Q2E!t4'h!uK1]!sZ&O1S:i!tM31Zg02WVS:jQ1q!v=+rg02Y3S:!vE%O1!v-$!'n3-!#^h+H!ty&f0O2Q85!sN%!uH:^!yu%l!uH0!%B%+!u/%S:m!tq,!#Ay$!uA,f0O2O!%?8%!uw%87!um$3!uO+!#U}'!s`$!'G5&WQ1u!u~%1!$_y'!s7,O!'G;6!sH/!'G>=!sM'BO!'GA5}!zC3]!x15!zC&:i!u%&!sT-!$5k%B!sT+B!zq4^!sG&O1S:n!ui0Y!tg&C!ui'Z!s7/!ui8!sH/!ui>!sM'D!ui6S:o!#cT+!u;$!$=O%D!u;+D!u;4ap+01E!u;%!&=H$p!'[T&E!&8<'!#XL$1b!su%F!su+F!su+aQ!{,+FO2S:q!&<]$ZJS:r!$:'%!$83$!u;$!$>k$F!{@<!#Fw&!{@+S:s!t2+f!ua$tg02[fS:u!t+&cp!#3K&[O3f!&#h'!zl'Gg02]AS:v!zq'!zo/!$T1Ee!#fI5!$xc2!$T-'g!#fIL!%@i,!#Wj+1h!#Wj8!%@?,!#>T/!#E/8!$200!$y7-!%ie$S:w!#Wt%x!#Wb&x!$diK2Q7;!$00$@O!&p-q6;!&6O?6<!&6OJ!#Ta?RQ5OQ7k!#Vi`!%kKH!%6L'S:y!t9\!t6A!%/0$N!#W#/!t6+!u2:?Q:yO7S:z!$#$Z!s+$!&76F!~6$8t!#}a$ZQ8s!$bk&FQ1Af1f3!#=f&f4f3O2Q!%6G,1\f4O2S:{!#UC&:MQ1kf5!%6p$:|O!%6K8!#?s&!&6}Kkp!%vT$o!}@&!$E,-2KfX!#=u$}!#zC2:}!&6}-!}U$H!s0&!sw&G!s5&fRf[f9p+01MO;!#MkRO3!$N~+S!$N~'P!tu,bO!#tb$p!&mN&FO5S:~!&8V$G!$PB$!#6\%p!&cW&G!#7m'GQ!%xL27b!sH4c!sH16}!sH3!#gv1!sE4!$H1:Up!&J~$!sP&H!u^&U!%[h2!w]/d!uf-!sa1!sG-!$uL6!sW3!u'6!sE0!$H@:Vp+01I!sP+I!u'&V!$HFM!%Qw+!#9J-!$eK'8M!#93Dl!#936l!#939nO!#xVE!}o1!#9B9!$DL464!$w&$;0O3!$G|9!$Dx-!sM0!#9hB!#9n/7!#9n-f7!sP69gf7!#z+/9f!sP5=Q1Af7O2!sQ07!$C?P!#7OW!$t+$8O2S;1Q!%M7+eO2S;!&I2&S;3Q8p!#iv\k!$<VA:!%5h,Z!%5h$;4!$<dL!t&?;4Q5XQ!u@+!#iZs!$B=H9i!$yT3Q:I!uQb!$xA$!#n[L!$HlJ6zO2S;5!$CQ6_!$CG';6O2S;7!%u&%!&+3';8!tUf;!${P'~O2S;9!t3%;5!t3+:!#@AwNQ!'0e/;;Q9m!vu-9s!$@,0!#@,Yp!s+$qi314__x7pB0131!#@G5B!#f>,!#5hGZQ1[Q38f3O2S;<!'JH%f9!#fI$1bf7!#l5$;=!#9V$[Q1bf8!s:&>!&<m$!#nl%!sC&4f8!$>+/5kf<O2O2S;?Q!$=>$9O2S;!#|:$bf9Q;6O2!so%!s7&1~O2!$_M$ZQ1[f7f9!$43$fC!#AZ=!#ArT!$=v,31!#B+4!s+$!%7O0kp+01R!,5Y%!$6$12Kf!'ac%!#B8/p+01_!s]$O2Q3<!s5$!sR&Q21!#:m'!sZ'!t/%!#;-,H!s0&f7f8fIfVfWp!'}8&Hf=OD!#B`R!$&f:!uB+e!#?x,!#>V0!sG-!#?x:!sW/!#?x5!sE0!$;:>f!tS-J!s[+J!sG1!tS;!sW/!tS6!sE0!$;F>g!tS-K!s[+K!sG1!$;LL!%j]+!#A]-k!#T%9m!#T%Mn!#At6n!#At8!$dS'!$;Lp>O4f2Q!$:kF!#6bV!%8o%!#6b+A!#>XF!%8d-;B!#8JB!$<1~!$<1_!vOW!$Z%%!vO'!vLG!$YJ,!$=I~!$=I%Q!$;790!$;7&;Cp+01T!},+TQ1bQ;C!$;=;0!$;=&;D!s_7D!$:h;0!$;C&;E!s_7E!s_@:1O2S;F!s_7F!$;O20!sL&!sI&!}C'f8f>!$;Unp!#4\1!#5X5!sE0!$;a5p+01L!sJ+L!si7!sE0!$;m5p!+'f$!sJ&M!si&S;G!#5~E!#5Q&S;H!#6%/m!#5$08!&]L1S;I!$;g8!#5H&S;J!#5x-!$rx6!s>$!$rx8S;K!#5{<!#Pn9!%Hi-!#P9,S;L!sP&;L!#PE-S;M!#PHE5Q7;O4S;N!#PK&5!#7;99f!sC%!$:t,;O!#7EY;3Q5_O7S;P!#GjZb!#7YG!%9M';Q!#N4u8p!$8h@kO7S;RO7S;S!tJC!#KxD!#K5[;;Q9l!#J`-!$::+;T!#J_a!$M`[!#JN,;<f5O2S;UQ1Zf7Q:L!#3D'8t!#cd&8s!$:%&[!#Jc$;!$b{,!#Jt$~O2!%YS&1[f5f7O2f>O2f@!#IC:S;V!#IRQ!$2yA!#IL-V!#e_$;WQ!#D1,!~i$2Kf`O1O2S;!'<O/S;YQ1[Q;!'FS$S;ZQ1[Q7}!sr$O2Q3<!#IU$!#3T$!#IU-V!#3m-H!s0&f7f8fZp+!+O[%LfAOA!#8bb!#7U,!#71/v!#71$[!#71<;HQ!#6K1;JQ!#5VF!#4o,!#3qD!#3R~7=Q!%>d+;\!|\-!|Q~!|QJ!|G+VO2Q!{:y;WQ;YQ!zR%9B!zR~!zRQ!$;L~!sL$mQ1rQ:~O1eO4i322NWpB0132i332Hs!s2$3!&[/J!$1/<^!$1/7!$&@-!$0tB!$->%!sh$!$0c+!sh0!$0P$:n!sm31Z!$$0+AO2!ug$!sZ$A!$02D^!$02H_O1O3S;]Q!$/m=^!$/m2B!$/m?!vm?_!vm8C!v'+C!vmD;]!vm7!sh0!$4?1_!sG&O1!v~?B!v~/B!v~E_!v~I`!v~%^!v~?_!v~3C!v~<Q:o!,-0%!v~9`!v~8!$/r-!v~4!ss=a!ss8E!ss+E!ss2!sQ$!$2m&[!$1k%E!$2m&\!s7/!$2m7!sH/!$2m=!sM'F!$2m6;_f0!uC8c!uC8!#x;-!uC'!sb,1!sb&d!sb1!uG&!#wj1!s?%Q3x!-WX%;!'6C+!v2'_!u0&I!v2'`!s7/!v28!sH/!v2>!sM'J!v28a!+~g$1Cf3!uH&f!uH14!t]%!#^81!s?%Q3x!&-]$!uE$!+Xz$hp!$6D&`f5!$EN/hO!$Bx,!sH%O3S;bf5!$E`+5!sR,!$E`'5Q;b!$E`'!+YJ%Q48!,$$$L!tB2O3S;c!$6N$!+YU$p+01L!&k:'!$$O%!%J@%!#AF-!$7`5MO2S;d!s9$rQ!%JL$!s9$e!~[3!$74%tQ!$6}'jp!$7&&bO3S;f!$7$4NQ!$6{4S;gO2S;hO2Q3MQ;dQ;hQ3qQ;eQ;gg02^NS;i!#3T4;f!wv+!#5L+N!uQ+N!#5L%!}A+48f6O1g02^hS;j!vn,6O1Q9Q!sr-!s;&O1S;k!vM31bQ;kQ2E!sJ+!t1%f0Q1?!%Ti%!|s1j!|78O!sy+OQ!{|&!$LH/!vl%lp+01ep!|}$3!to23!to%!sI$Q!st+Q!to$l!to&3!to,i343INbpB1134pB112v!s+$~f6!u,$?!'b4$!u6+!%W0'f1f0O4S;m!uF&n!uF0!sM,2f1O4S;nO1S;op+01S!tc+S!tc$oQ3xQ;n!~g%p!ui0!sl,3f2O4O1S;q!uy%!#[}$ip!|%$3S;r!u|1!s_,4f3!s_%sO1S;tp+01U!tO+U!tO$tQ2EQ;s!v0'!v%5!s+$]f0!v%;!'eR'!uc%!v6%u!v6%21!v69!sZ,!uQ$!vC%vO1S;wp!#En%!tr%V!tr$w!vC$v!vC%x!vC9!sy,!uk$!vP'y!vP&3!yP+kO3S;zO3!$q[E!$pT';!#[V'!s>'!$q[7!$pT9;|!#\r8:!t,+}Q!#\r-:!#\r9<!t,:~Q!#Jh+!#k`1!'&][!'LBQ7k!':3-<0!#Mp'<0!'#?^0!'#?/0!'Ka+ZQ!&1i-f3!z{+!#MF7f0!$8:$`f<f9!'b[%!#KvN!|j7!z-,5f4O!|w'<1O1S<2p!&08%!{'%XQ1bQ<2Q2EQ<!#4%'epB0!|x$0!|x$012~i352z0!s>$!%>w$]i362a!s8%!+d=%i371pn2001137!#Kn$12012]!sK$7!#L6,!sF,3712]f2!+e1$O4O4!%P^&!$;|&Z!$;|'W!#X5'!$7#$nO2S<!|J$Vp+01MO5S<4Q!%d45!$=j%i!$^k%gO1Q;fp+01eQ48f7!sD%Tf1!%d$&!%b<$!sB&O1S<!'Ps%!{Y%!#7O$!s@&!-~>$!vb$5Q!s4%!%d'<Q48!-\8$S<7!sx5!s@&8!sx,7Q!s4%!%d0<Q48f!&nY$!su4;!su%!#~8+!sT%!s=$Q!s=%!%d;:Q48!-P>$S<:!se2!s=$Q!s=%!%dD:Q48f>!tc'!sb-?!sb$!sF%?!sF'!sk-!%dN423!wb$22!x$%20O1Q;zp+01nQ48!&$#$IQ!%d:$h!x5%d!%d:$<!|b$]f:fMfHf@f<O2!%d@0!sf&O1S<<!tb&!$ZR'DQ<;O1S<=!wQ,=!|/$!%g5$<<!vO$!t}6!#EX$23!t}&1!#>U&24p+01mp+01lO3S<>p+01oQ48fA!u9%2!-4x$!#6I$4!#`R$bO1O3S<?p+01^f;g02_CS<@!su2Q<?f^O5!#@Z925!#@Z7ZO!~]'Z!#@Z<27p!#=d&o!}I%[Q2ZQ;lO2S<A!vj34!vj%B!vj&!-s+$2S<CQ2D!wk,n!tN%j!wk&DO1S<E!w+,E!w+$D!w+%!%Fg%!%p{%Q!#Gm%!vK%h!vK+:!vK%hO!%'<$!$/=$w!s+$z!#Aq5A!#Aq8!#Ab&29!vN-!#AK$^!vJ+^Q!#A;/!#A#';!wY'23!vF/tO2S<F!vF2!#A5+5f4!#7<$GO1S<H!up$G!vR%I!vR/2!$l+%n!vR&JO1S<K!vR,K!s`$J!vR%H!vR3!t>,6f5!t>%L!vb&l!vb+>!vb%l!vbI!#BR:!#B6'<!vb/wp+01a!vb+aQ!#AZ/!#A9'>!z/+6!vb-<2O2S<M!vb;!#;,+!uS$!vo'NO1S<O!v5$N!vo%P!vo05!}\%1!vo&QO1S<R!vo,R!s`$Q!vo%O!vo%F!#CW;7f6O4!vy'S!vy&o!vy+!~>$K!,y?$O3S<TQ5p!sr<8f7O4f6O!~_$BQ2Bp-0f0g02`_S<Up-0f2Q4vQ3Qi383clsn0112!#b:$013710138i397ab_kindi3:7ab_addri3;7ab_size!s[+13013913:13;i3<1!#>3$<g02b;!u>&p!u>+!,V+%p!#4B$Vf0O6Q3Qg02bWQ3Qf0O!$wu$!+&U%Q1rQ<TO!sy%2w!s+$z!#?:4!#?4-!#?--!#?%W=f<f;f6f0O5!#884A!#4L$W!#4L%A!#88,?O1S<X!xm,X!xm$!%v#$<!%t@%!#6Z86!#6Z7[!{R+[!#6Z=8!z@$p+02!#|T$!#6O'!#6/1o!s{%k!zj&YO1S<Z!t{,Z!t{$Y!#6//!up15!up%[!up&5!up,!xQ%i!xQ+;!xQ%i!xQ%\O1S<]!t8,]!t8$!$>/$<!&LU$3Qi3=2DFpB113=!#6wAB!#6wA:!#6w3_!vg+_!#6w9!#;$$p+024!vc%!#6l&!#6@1!#?+$1o!vc&^O1S<_!uQ,_!uQ$^!#6@/!vc-<LO1S<`!sK$L!v[1m!v[+?!v[%m!v[%aO1S<b!t0,b!sc$!'yD$<!y&%3Q!vUG!#6jC=!#6j3b!vU+b!#6j9?!z?+!%tp$!#6_'!#5~16!#B['!vU$cO1S<d!uK,d!uK$c!#5~/!vU/SO1S<e!sK$!&#=&Q<VO1S<f!sk,f!sF$!-v<$<eO2O2f[p+01gfIO!$1Y+p!#A&&g!uS+g!#J=$24!$\[=2CO!$@_+!sa1!sG-!$B4:!sW/!$2o5!sE0!$^`9!z[$1h!sP+h!u'&5!u'?D!u'-!sa1!sG-!u';!sW/!u'6!sE0!$^`926p+01i!sP+i!u'&6!$^`M2IO!$D%42I!xU$!#WA4KO!$D%K2LO!$D%42L!t#5!s>$NO!$D%BQ!#U'+!s%+!$^q98U!&kF/<g!sP4!%};'b!sP1h!sP&!s/,!sb=8U!']&/<i!sP4_!$_},9O3S<j!sS+k!t-'!s/+i!s/4!sJ4!$aS=!$t%-8aO3S<l!#TM%!$a^,!uC+!u^9!%~~i9f!%M2/!%~~69h!%\p1!s?'6mf6Q!,-s$S<m!$H~v68!$H~0<n!$`XL68!$`X$<o!$`XLG!tqU!#^M%]!$c?&7O2S<pO3S<qQ!&j:-!$`8I8fO3S<rQ5!,&0,!u/y!tn%!%|TI<o!t`j!$1?X!tM%!$cD-!$_HW`!uh0S<sQ8pO7S<t!$eo~!$eo6!xO%!uF/;R!$edg!&sa+<u!$5kZ!va@]!}G2v!}GG<q!yN59l!$cQ-S<w!$cV`!s+$!+m/L!#hA05!#hA/!#?+1[Q1b!+4V$S<x!sO%!s9$1f5!$?p$!sN/4!s;$7!sK%;=!+m]-f9!s:$>!%yw38!$c'$O2Q;?Q;!'Ov%f8!%{Y/8!&s;$!$@d>!#m6/<y!#j6:!s+$!%z6G!%T-4N!#H\$|O!u|$!%yp52?Q!%yp;2?O2!sI%!si%fAfBp!#G-$!t''f8f;f<fnfvfwf?!$8s]!&cJ1!u7+E!#D2,!#Bh0!sG-!#D2:!sW/!#D25!sE0!$br=2F!tS-j!s[+j!sG1!tS;!sW/!tS6!sE0!$br=2G!tS-k!s[+k!sG1!%w@MK!#Eo6K!#Eo9M!#EoMN!#Eo6N!#Eo9P!#EofaQ!#D%,z!#Ed>!#E1'!#CF/S<{!#E3<]!#E]0|!#CX&z!#F8>:wO!#DK2|!s/4z!#EN>8a!tC-}!uJ=]!sP1~!t''!s/+}!s/4!sA+{!sA-!#EtQ!#DlD!$eN,!#8y~!#8y=:9Q!#6Tx!,zL%~!#6T<A!#6T=A!#6T$A!si&fCfDp!#Tn$!t''f8f=f>fpfxfy!$HI_!&rx3!#3C2!#4?5!sE0!$aY9l!sJ+l!si7!sE0!$aY9m!sJ+m!%vNL!#45&S=0!#4e/M!#4e9O!#3d7S=1!#4h8!#4;&S=!#4k0P!#4k9R!t,:3!$Om1!z`:!~11!$ah-!#3x-=4!sP&!s/9!%vg1=5!#POC7;!$aQ-S=6!s5/!$b119f!sR17!#Pg15!#Pg+5!#Pg&=8!#PgZ_Q!$a2G^!#L9q!#Ge?!'@T1=9!%E0$!#KHF!%sk,!sH:!#Ii[<v!%,A<S=:!$X4~!s+$s!{HIZf5Q84!%tt%!#3I&2Zf6!$a7+9uf9!#3i,8t!+:v$ZQ8s!%+k$Q9y!s_%f7!s^$?O2fA!#GsA=;!#8EK!%u/Nkp!#a4$bfFfEO2O2S=<!#8g/RO1Q2Kp!$TA%2S==!$an/=>Q1[Q==!$an$=?!#8~+C!%/}$=@!sV1A!sV$@!sV&BQ!$bF&26!#9:$C!t<,fF!tk&!tW'f8fAfrfzf{fCOB!#99b!#8+,!#7`/!%u>A=0Q!#6k1=2Q!#5vI!#4y,!#3Y_!$a9-!|%~!|%V!&9U$!&y\$!zqy=<Q=>Q=?Q=AQ!yV%9B!yV~!yV;!$a4~pB013=!sR$!#|N;i3>2nb!s>$>i3?2A!s2%?i3@2p!s2%@!#|`]>f=f<f!sH%6pB2!t^$2!t^'!%ul$!%w,C!u2%!%w#B!sL$mQ1rQ<4O1e!$@u$!uc1!$clB!s+$1!sL712?!w=0Q!$_S2^!~g$!#7l$D!$\=7!$_S1`!sG&O!$_S?CO!$_S,C!#}/&!$_S<`!$_SHaO1O3S=C!$_S>`!$_S2D!$_S<!v+2=C!v+7!$^N/!$fH%p!us?D!us/D!usEa!usI!$;;$=D!us?a!us3E!us:Q;_!$bF$!us,D!us7!%j5-!xy3b!sG&!xy2!u8=c!u8%E!t77!$`7/!t72c!sG&!t7/!sg$!$_^&]!$^\%GO!$-$%^!s7/O!$_^6!sH/!$_^=!sM'!/G8-!#7}$O2S=Ff0!u_8e!u_%G!u_7!%A--!u_3e!sG&O!xH+!s~%!%~[&!$`d+!s{'!uf&!%@V-2F!s{1f!sG&!#Qj$!vT-a!uR&K!vT'b!s7/!vT8!sH/!vT>!sM'L!vT6!$c1$2Bf!-bW&h!uK4!$c4%!$]@1!s?%Q2E!$c4$S=H!u^1i!sZ&!u^+!su'!$:s$!$_3/!su%5!su%!+VJ$=I!su1j!sZ&O!z%1e!uQ&O!vS'f!s7/!vS8!sH/!vS>!sM'P!vS9!uE+!$NS%P!uE+PQ9N!u21mp!,dR&Q<@p+01np+01g!t4$f9f!$eW'f9!$`&%!sF-O3!$eO$Tp!'7D'!$eO2!$6x%!$^R-!$eO5SO2S=J!s9$!%v+&op!$ff&gO3S=K!sM+L!$ec>;r!$eO4T!$eO6=MO2S=N!$eO$=JQ=NQ3qQ=LQ=MQ!$eJ7!$_g-!}V'!%=R-!$eJ0f:Q!$e@&f:Q=K!sc/:!v159OO2O2f0f2!$Tj+fEf:f0fCf:f!#C7$1Sf2f1O6!#>5-3!t>%v!#>5G!#>[q!#:f-EO!#:f,E!#:fDb!#:f:=E!#:R>b!#:R2F!#:R:!tn&q!td,F!tdEc!#<LH!$ra$!tu>c!tu3G!tu8Q=F!}c%!ve+G!ve/!#:/$2!sG0H!sG/HO1O1Q;af0!sG,J!sG/!#7T'!$o{$!s9$!}W3!$UG%!%Bw-!}W6LO2S=O!}W&;c!sX'!}@>9Q!}@5M!}@6O2S=PO2!}4$OQ=Pf1!#h9$!$]O&Y!$]O'V!#Sq'!$s`$!#ou%U!t[%5S=Qf!t4%f!%rM2Zp!#8q3p!'=G&!#ci1!$^H$!#9E1!tC%i!#rF1;GQ;[!sf2p!&'i&!#98-!'=$29V!sH4!'<b3!sH3!#e?5!sE0!%q^:\p!$q'1!'<g%2HQ1?!x'%O2S=RQ=R!{O&=Rf0Q1qO3S=S!sn%g02c6S=T!sU%f0O3S=!,XU%!s~'Qg02cSS=V!sJ/!uK$O2i3A2ivpB013AQ3Qf5!t:&!t,'Q!ss%!#5f-!sa'S=X!td,1!td&Y!s]'!t_'1O3S=!xR$!#77-!tZ+!sE$[!v:,!st%3!st&\!st34O3S=]p!,L4$!st&W!st,!sE$^O!&s~$d0!$]S+f5f1O4S=_!st$!sU'5O3Q9MO2S=`!#iYE8O!#w=5!'^]$!#iV4:O!#w=L;O!#w=5;O!#iP8=O!#w=B!#X$9!#iJ0!&0@/!s/$64!$<Z$=a!#h}$!+'=%=!'=%&!s/9!%LW,=dO!$;+::G!&`J':F!#hw14!#hw+!&`</!#\FC!$23?pQ5XQ5\!#gC'e!#fMZn!&1f$!#iNo=9!'}}?<s!'}P3!#wo9S!uLZ9l!$31G!%\+&S=f!%L%7!&V[~!&V[E[f2!-Ai$=g!#3-$f4f2!%n5&aQ1ZQ9v!-;+&9x!'-G$Q!#iC'!%nJ%8sf;!#7d%f=Q1k!',s$!&_=>!#aDE!&_:P!#54'>O3S=!%/e$!~l&b!~T-2K!/]a$S=i!#z]2=i!+#%1n!#i+%j!sP4!-tx$!#69%aQ=j!#=?$n!#5l+!tT$!sE&!tL+f8fAf]fef9!&Y+Ti3B2HIpB213Bi3C3Hr'pB013Ci3D2IN!s2$D!#_kF3A!sL7!#F},!%^w19Y!#<O3!'QP3!sH3!#=b5!sE0!$3T5:4p!#O-1!'+_4!sH3!t56!sE0!$365:6p!%/|1!'+M%2HQ!#>b$=Xp!#=_'7!#=_8!%,U-!#=_&!sM$!#=O'!,kE%!sM'VQ!#=5-!#=$+]p!-$Z$!sM&YQ!#<f$Q=_Q!#<<G:!#<<6:!#<<9<!#<<M=!#<<6=!#<<9?!#<<FQ!#<3:57Q;0!#~L'l!#;]&l!&2U=8y!+&`I!#:P[;AQ5J!$GkvZ!%_N?!,U^b!#9Y/!+9En!#9Q%!xA;!#92$7Xf4O2Q6@!&%^'4!&CM$!+7~u!#80$cO!#800!$e4,2S=!-L|3=m!#7^-c!s^1!#Lg$Q=!sB'!s?'f8fAfgf9!+7zT!#7S$!#7L$!#7F|!#5m$!#5$-!#5m5!sE0!$4d9R!sJ+R!si7!sE0!$4d9!#LP-!si%f8!&Uy+!sJ%!#L0-!t5'!#WK'!+v,:!/8>-!s;-!,in&!s$=S=np!%t24=n!+1K2!'Rm/2!tdD!0yM1!s;-!0w,C=o!t_7o!t4$TO!%2+0!w@%!vP0!#<%'f0!#dB$!%c]7!wO0!sY$f8g02eV!sl$!#Z[$!sa,!#z>4!zQ,f!%\lk=Q!%\l%E2NA!{P$Ei3F3Hci!s3$F!#`JB!u[$!#]r=d!#_X;G!#]a>d!#]a2H!#]a8!tH>e!#_<Hf!#_<Be!tY3I!tY6!#^M$!tV8g!tVIh!tVCg!tV3K!tV0!tH6h!&gQ-!#_D%!tO=!0/I-!&h6%!s}$kf2!#h41!ti4h!'zN$!ti,LQ!,&t%!,@}&!#nZ&c!#mX%MO!#aY%d!s7/!#nZ7!sH/!#nZ=!sM'NO!#nZ8!v91jO1!&WY+!v2=k!v25!'W>'!v2Bkf4!v21OQ!+^c%3!sP2lf5!sP1PQ!+J3%3!vZ0g!uX&Q!vZ'h!s7/!vZ8!sH/!vZ>!sM'R!vZ:!tx'nf7!tx1SQ!+;N%!/28$AQ!+1X%1AQ1p!u30lQ1u!y$$!u0$m!s4+!u,8!sE+!u&>!sJ$2!u#6pB112!/UH$!$W6'\Q!+3M51!#ky-!y0'21O1!,SY+29O2S=p!y:?22!y:5!,RD'!y:3!t^+!sI,!t1%qO2f6!tV02!sn&=qO2S=!,EoE!'B#'Q!#K>-6!#K>98O!#K>L9O!#K>59!#K>9;O!#K>?!#K8,!#K>69bQ=!'x-&S=s!#K>&s!&iWK5!$I{+3!#_s/!sU'=!-[71!$sWv!&Uz-67O2S=t!$of'!'@1s6;!'?_?6<!'?_%S=!$I/D!$t1E!uK$91O2S=vQ;7O3S=wQ5X!&kZM!t3E=tQ!&R-&=v!s}K!wnV!,YS%!,JJN!&m'+=x!tc/!tL:[Q=xO7S=y!#b7a!$CQ6!|a;;U!#aA+!#aZ%8s!#aZ&[Q1bf6Q;6O2S=z!&-a,6!&-a$!%QQ'f5!#;1+!#4R${!#4n-5O2Q!&l5A!#PX<!$DG;f!-\A/!%:3-2S=|!#PH3|!#PH$!%~g';O!%~g,!#4>-H!s0&fDf7fcp+!-Tt%Uf8O=!#POR!uz,<!v>%<!v>&}!%Y1%2n!#G;&!#9$93!#9$4!sq+!#9$2S=~!sp>4!sp5!+52'!sp1S>!#;S+!sJ,!u/$>1!$4a$!t-66!t-5!'fD'!t-'Q!$7j2!,,c$!s\,1O1!'eY+!$7a&!tY'!'W['!#Ev$!$692!%NQ/!$5u$!'EG+!$5u$ft!$vX%!/qZ+f5O1Q=I!%dxG?!#;|6?!#;|9A!#;|MB!#;|6B!#;|9D!#;|Y8x!#;q$>2!$`%5=a!#<8&>3!sE&!s/,!&lW6!+dy'S>4!sW4!s/+4!$k?:!$`T>@!$`?2>!#=&05Q=7!#<}^_!#7cA!+/x$6O2S>5Q!+v0+;!-687!#=,f!$`0E!#t4'!#;ZF<pQ=tO3S>6!%,{l!tOJ!tA%>!&h$&!vJG=!%+Fw!#{B%!#=FN>6!xN5!#<|+!#<z~!s%%!+w0$f4!z%%!#wK+Q1[Q<x!%'+,8s!s9%!#es$O2Q8u!#<w'!+x4'9w!sU':{Q={!#<m?!#<g^D!#<g$rO1O2S>7!#<g2>7!#<g%9!#<],!+L%$Q!+L7%!sn+fMf7f8fl!#f&Vi3G2BKpB213!wG%!$V+8!$W=81!#f0A!#_'=!#:=+:O2Q=p!w~%=rQ=~!sA$!#R3&mQ1uQ87!%jM%>8!#R;$nQ>8!#R79!sA$!#R3=n!sw&=O1!#T96!'qk'H!#?,%f<O2Q=}!#{/$Y!s`&f3!$;s124O1!s|'!#R_&=O1!$;w2!sI+S>9!s;$rQ<>!s;-:Q!&+}B!%L`$n!v9$!'<|2Q!+}2$!$<93S>;O2S><O2S>=!$FV$>9Q>=!s/$:Q><Q;iQ1AQ>;f=Q;j!#T],!z8'f=O2Q>!tq$>!uC+!s;$:uQ<>!'aB$S>?!tX/=!tX%!%SG$3qQ>>Q>?!&J@={Q!%{q1;}Q;~!~U<=d!#;R8@f2Q=7O4f1Q;N!#Q2~!#5z,!'j2t^!#Q#?5a!'i`J!u=?!#Pc$!%F+%6O2S>@!#Pnl5R!#Pn~!#Pn+>@Q!'=6/!'>F/!'<o+!#9~~!#9~'Q!&{>$0!$2d%5lQ1[Q=z!#OK$[Q!-#t$!#Oh06!#OL'!#:$'!+;:'!#3B$!#Od~2<!#9{$j!#4+$!/,#3>A!#Od1<!#9m'<!#OZ'<O1fE!#31,7fdp!-|m&V!#OdW>>eO3Q:_Q1A!#3H%!#3V%g02g9S>Bf=!'3P&!$Ro%Kf=f2O2O4i3H1YpB013H!#P0,>0!#b=?5!#NA4!+[_'!&;71!#:9-o!#9@%>!#:9$CO!vA$0Q>C!#:98!sA%!#:9<20!sw&?!#:98!#PN87!u35!#Op'!#PN<8!#PN4!#P5+!#PN+!ua&23!th&B!ua%D!ua%4Q>D!ua:!sA$!ua>4!sw&C!ua<!#QY/:!#QY4!$mu$fD!#QY%!xJ$!v70=!uY5!$gE$fG!uY79!t`&H!uY%E!uY%:Q>E!uY:!sA$!uY>:!sw&I!uY8!}E$!%l&&5Q<UQ<U!#3O%!u=$Q2I!&1'&!uF&C!uF0Q2If3f2f1O3S>FO1S>Gf!$QR$fMQ1bQ>GQ2EQ>F!#|G/!ub'?!ti&N!ub%H!ub%@Q>H!ub:!sA$!ub>@!sw&!1x4$>I!sR+S>J!uh7pB113;!s+$:!%kC1!uq$Q9Rf2O1!uv0D!uv3Q9Rf3O1!u{'KO1S>L!2'C$kfN!u{$L!u{$K!u{'g02h[p,!&,'1F!uu%E!&,'%CO!%sJ&Fp!%l;&>O3S>Mp!%<p$!s[/D!s[&BO1Q!sG%@f4!w_$Op!~0$!&+~$!sp-!u/&4O1f3f2O3f1O5S>N!#3W$>Nf0OE!wr0@Q>!0/5$2A!s0$O3Q>J!x>2A!wE&P!wE%!'s}$2BQ>O!x>:AQ>O!x>-!sq-B!sq&Q!sq%P!sq%CQ>P!sq:!sA$!y1>C!sw&!1td$>Q!~K7!tL+CQ>Q!vw'>Q!t@:D!sx&S!|g0Q;j!sn,E!sI&!27K$>R!sz%FQ>R!sz:!sA$!zs,S!sI8!sz%U!~-6f1Q>Sf!$,0$yO4i3I1!&a^$I!s+$0!$'i>212!$4N%!s+$~i3J2bn!s^$Ji3K2b!$+b$Ki3L2pq!s2$Lf0O1!#?`+!|D+2J!|D,S>T!|G<!0T4$!|G'UO1S>V!|G1V!|G$U!|G'p+0!#LB$OO1fE!#Lj2F!#=7$O!#Lj,O!#Lj8!/_U$>W!#Lj%>M!s;-X!#LjD!t<$!|_$?O3S>Y!#Lm4P!#Lm7ZO2S>[O2S>\!#Lm%WQ>\!s/$XQ>[!#Lm&ZfO!#Lm9!$HS$fO!uJ&S>]!#Lt+OO2S>^Q:uQ>M!s3%_O2S>`!te/O!te%!}E%3MQ>]Q>`!s/$^Q>_!tN&1A!ux,!v%/!xM%>T!u{&Ip+02Bp+02A!#aH$ZQ1[f1f!$9^$fR!%]%$0O2S>aO!#@J+=O2i3M1!yc%M!s;%38f4!tK6!tB+!yA%6!#7/'!tO%!#e}$!wQ$!tO0!$;r$fQQ!tF3!tA%f3!t9,!t025O1f4!t0$>Y!sw+4f!$KZ$fP!%_6$!xZ&!s}'f2!$pV'!sl&!#6Q'S>bQ>M!so+3!x,,1b!sH$!yK%!#7A4>bf1O5f0!#E2%!&%'$!#E^'O!{M+Q>B!x:$!#EY-]fOfDO2O!&0O4J!}v'N2cl!s2$Nf0O1!&2F%1021113711138!sD$9!#>7&!sH+131!&2h'!xJ%!t3/!$8NBi3O2b!#3?$O!sR7!#ZO;!-9=/i3P3A47pB213P!sS$!$vA$!-LN$SO!+bD$!$Bh$2!taC!s+$n!sL'1!sL?o!sr+1!u%@1!u%5!sF~!sF$i3Q3NF2!v1$Qi3R3NB!s3%Ri3S3APX!s3$Si3T3XNS!s3$Ti3U2XH!s2$Ui3V3TL!sY%Vi3W4IN!#QR$3Wi3X3B2T!vl$X!tV$y!u~7!vL/i3Y3B!$K8$3Y!vy+!sS6!#a,$Z4IN!#NT$3Zi3[3IN!tW%[i3\2ND!s2$\i3]2VE!s2$]i3^3FKF!s3$^i3_3VSZ!t;$_i3`3INF!s3$`!zLEa2cf!sR$a!zL=i3b4ESPn!t<$bi3c2A!vS%ci3d2A!u-%d!v7%i3e3VF!uo%e!vDEf3FK!#5\$f!sSEg3FKR!sS$g!sSEh3TO!|%$3h!sSEi3IN!$LR$i!sSEj4FR!$}g$3j!sTEk4AB4!'T?$k!sTEl3AA!tW%l!sSEm3ALS!sS$m!sSEn3ALO!sS$n!sSEo3A!uX&o!sS?!z{%p2H!$P$$!#Z?$!$9A%g02j=!#IU+fKQ1zfKO1fFfEO6ei3q2Z!wf%qi3r4SLC!{#%ri3s3DL!xV%si3t3E!0h^$3ti3u3HP!$ah$ui3v2H!sg%vi3w3ES!s3%wi3x3AO!z@%xi3y3slc!s3$yi3z4dle!#CU$zi3{2A!%&|${i3|2A3!s2$|i3}2A!us%}i3~2A1!s2$~i402!/}7$40i412!/}Q$41i422!/}k$42i432!/~,$43i443LA!vq$44i453LBL!s3$!&CJ$3i462m!uC$4!+s%$@i472s!s8%7i481s!s1$8i494RNG!s?%9i4:3RNG!s3$:i4;1!~I$4;o").
Qed.

  (* ===================================================================== *)
  (** what the call keeps                                                   *)
  (* ===================================================================== *)
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  Let ACI_DSLC := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_dslc _ _ LAWS.

  (** the raw keep of one address across the call (its byte and its writability), as zc_postuA's frame rule gives it *)
  Definition rk2 (m m' : mem) (x : Z) : Prop :=
    m' (Mem.wa x) = m (Mem.wa x) /\ (wview psegs m (Mem.wa x) <> None -> wview psegs m' (Mem.wa x) <> None).

  Lemma rk2_rd : forall (m m' : mem) x, rk2 m m' x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rd_keep psegs m m' x.
  Proof. intros m m' x [E W]. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.rd_keep_eq; assumption. Qed.

  Lemma cells_rk2 : forall (m m' : mem) A cs, rw_cells psegs m A cs ->
    (forall x, A <= x < A + Z.of_nat (cells_size cs) -> rk2 m m' x) -> rw_cells psegs m' A cs.
  Proof.
    intros m m' A cs C K. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact C|].
    intros x Hx. apply rk2_rd, K, Hx.
  Qed.

  (** the scratch blocks of two decompositions of one list are the same blocks *)
  Lemma tail4_2A : forall (l l' : list ablk3) (q1 q2 q3 q4 q1' q2' q3' q4' : aptrA) (B1 B2 B3 B4 B1' B2' B3' B4' : Z),
    l ++ [(q4, B4, 32784); (q3, B3, 32784); (q2, B2, 16400); (q1, B1, 8208)]
    = l' ++ [(q4', B4', 32784); (q3', B3', 32784); (q2', B2', 16400); (q1', B1', 8208)] ->
    q1 = q1' /\ B1 = B1' /\ q2 = q2' /\ B2 = B2'.
  Proof.
    intros l l' q1 q2 q3 q4 q1' q2' q3' q4' B1 B2 B3 B4 B1' B2' B3' B4' E.
    apply (f_equal (@rev ablk3)) in E. rewrite !rev_app_distr in E. cbn [rev app] in E.
    inversion E; subst; repeat split; auto.
  Qed.

  (** [a2_zkeepsA]: what uncompress2 / uncompress keep of the caller, per kind of address, from zc_postuA's frame
      rule at target_run's sp: the stack at and above sp, every callers' fake frame but the two locals' cells (the
      sourceLen cell only on the uncompress2 path), the shadow of every callers' fake frame, dsl.c's statics but
      the hook's counters, every block of the list but sc_out's, and sc_out's block outside the destination *)
  Lemma a2_zkeepsA : forall (F : actxA) RNG (s : PStateA) (m m' : mem) LA LBL (LA0 : list ablk3)
      (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 dlen slc : Z),
    actx_okA F -> ac_s1 F = ac_sp F ->
    AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m ->
    LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] -> 0 <= dlen <= 16384 ->
    (slc = ac_fr F + 96 \/ slc = 0) ->
    (forall a, 0 <= a < 2^64 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) (ac_s1 F) a ->
       ~ ZcStmtA.zcXA (A2 + 16) dlen (ac_fr F + 64) slc a -> rk2 m m' a) ->
    (forall x, ac_s1 F <= x < 2^47 -> rk2 m m' x)
    /\ (forall cl bA bn x, In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake cl) bA bn) (ac_fk F) ->
          bA <= x < bA + bn -> ~ (ac_fr F + 64 <= x < ac_fr F + 72) -> ~ (slc <> 0 /\ slc <= x < slc + 8) -> rk2 m m' x)
    /\ (forall cl bA bn a', In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake cl) bA bn) (ac_fk F) ->
          bA <= a' < bA + bn -> rk2 m m' (shadow_of a'))
    /\ (forall x, A_DSLC_LO <= x < A_DSLC_HI -> ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA x ->
          rk2 m m' x)
    /\ (forall b x, In b (ac_lb F ++ LA ++ LBL) -> to_ablock b <> to_ablock (p2, A2, 16400) ->
          ab3_addr b <= x < ab3_addr b + ab3_size b -> rk2 m m' x)
    /\ (forall x, A2 <= x < A2 + 16400 -> ~ (A2 + 16 <= x < A2 + 16 + dlen) -> rk2 m m' x)
    /\ (forall x, ac_s1 F <= x < 2^47 -> rk2 m m' (shadow_of x)).
  Proof.
    intros F RNG s m m' LA LBL LA0 p1 p2 p3 p4 A1 A2 A3 A4 dlen slc AOK ESP HP ELA DLR SLCZ ZP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ESP as ESPn.
    destruct VFK as (cf & INF & VSZ). unfold A_V_OFF, A_V_SIZE in VSZ.
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FKF.
    assert (IN2 : In (p2, A2, 16400) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
    assert (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact IN2).
    pose proof (blkA_range AI _ _ _ F LA LBL m (p2, A2, 16400) HP IN2L) as (B2K & _ & B2T).
    unfold ab3_addr, ab3_size in B2K, B2T. cbn [fst snd] in B2K, B2T.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B2K.
    pose proof (In_LBa_l F LA LBL _ IN2L) as IN2B. unfold to_ablock in IN2B. cbn [fst snd] in IN2B.
    assert (INFB : In (FKBa cf (ac_fr F)) (LBa F LA LBL)) by (apply In_LBa_fk; exact INF).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN2B INFB
                  ltac:(discriminate)) as D2F.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in D2F.
    (* X by its parts: the destination, destLen's cell, sourceLen's cell (the uncompress2 path), the hook or errno *)
    assert (XH : forall x, ZcStmtA.zcXA (A2 + 16) dlen (ac_fr F + 64) slc x ->
              (A2 + 16 <= x < A2 + 16 + dlen) \/ (ac_fr F + 64 <= x < ac_fr F + 72)
              \/ (slc <> 0 /\ ac_fr F + 96 <= x < ac_fr F + 104)
              \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA x \/ (RERRNO_A <= x < RERRNO_A + 4))).
    { intros x [Hx|[Hx|[[NZ Hx]|[Hx|Hx]]]];
        [ left; lia | right; left; lia | right; right; left; split; [exact NZ| clear - SLCZ NZ Hx; lia]
        | right; right; right; left; exact Hx | right; right; right; right; exact Hx ]. }
    assert (HKI : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA x \/ (RERRNO_A <= x < RERRNO_A + 4) ->
                  AddrAU.d_fa_n <= x < (AddrAU.d_builtin_tls + 0x28)).
    { intros x [Hx|Hx]; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hx| unfold RERRNO_A in Hx];
        lia. }
    assert (XNS : forall a', 0 <= a' < 2^47 -> ~ ZcStmtA.zcXA (A2 + 16) dlen (ac_fr F + 64) slc (shadow_of a')).
    { intros a' Ha' Xa.
      assert (SR : SHB <= shadow_of a' < HIGHMEM_LO).
      { unfold shadow_of, SHB, HIGHMEM_LO. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia. }
      destruct (XH _ Xa) as [Hx|[Hx|[[_ Hx]|Hx]]]; [| | | pose proof (HKI _ Hx)]; unfold SHB, HIGHMEM_LO in *; lia. }
    split; [| split; [| split; [| split; [| split; [| split]]]]].
    - (* the stack at and above sp *)
      intros x Hx. unfold ARM_STACK_A in *. apply ZP; [lia| left; lia|]. intros Xa.
      destruct (XH x Xa) as [Hr|[Hr|[[_ Hr]|Hr]]]; [| | | pose proof (HKI x Hr)]; lia.
    - (* a callers' fake frame but the two locals' cells *)
      intros cl bA bn x Hb Hx NL1 NL2.
      pose proof (FKA _ Hb) as BK.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in BK.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK.
      assert (INb : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake cl) bA bn) (LBa F LA LBL))
        by (apply In_LBa_fk; exact Hb).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN2B INb
                    ltac:(discriminate)) as D2b.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in D2b.
      apply ZP; [lia| right; right; left; eexists; split; [exact INb| cbn; lia]|].
      intros Xa. destruct (XH x Xa) as [Hr|[Hr|[[NZ Hr]|Hr]]];
        [ lia | exact (NL1 Hr) | apply NL2; split; [exact NZ| clear - SLCZ NZ Hr; lia] | pose proof (HKI x Hr); lia ].
    - (* the shadow of a callers' fake frame *)
      intros cl bA bn a' Hb Hx.
      pose proof (FKA _ Hb) as BK.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in BK.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK.
      apply ZP.
      + rewrite shadow_of_div. unfold SHB. clear - Hx BK AH. Z.div_mod_to_equations. lia.
      + right; right; right. exists a'. split.
        * right; right. exists cl, bA, bn. split; [apply In_LBa_fk; exact Hb| exact Hx].
        * symmetry. apply A_sitesA.shad_shadow_of.
      + apply XNS. lia.
    - (* dsl.c's statics but the hook's counters *)
      intros x Hx NH. pose proof ACI_DSLC as (iv & IN & L1 & H1).
      apply ZP; [unfold A_DSLC_LO, A_DSLC_HI in *; lia| right; left; exists iv; split; [exact IN| lia]|].
      intros Xa. destruct (XH x Xa) as [Hr|[Hr|[[_ Hr]|[Hr|Hr]]]]; [| | | exact (NH Hr)| ];
        unfold A_DSLC_LO, A_DSLC_HI, RERRNO_A in *; lia.
    - (* a block of the list other than sc_out's *)
      intros [[p A] k] x Hb NE Hx. unfold ab3_addr, ab3_size in Hx. cbn [fst snd] in Hx.
      assert (IN : In (to_ablock (p, A, k)) (LBa F LA LBL)) by (apply In_LBa_l; exact Hb).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP IN) as (B0 & _ & BB).
      cbn in B0, BB. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B0.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN IN2B NE) as DJ1.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN INFB
                    ltac:(discriminate)) as DJ2.
      cbn in DJ1, DJ2.
      apply ZP; [lia| right; right; left; exists (to_ablock (p, A, k)); split; [exact IN| cbn; lia]|].
      intros Xa. destruct (XH x Xa) as [Hr|[Hr|[[_ Hr]|Hr]]]; [lia| lia| lia| pose proof (HKI x Hr); lia].
    - (* sc_out's block outside the destination *)
      intros x Hx ND.
      apply ZP; [lia| right; right; left; exists (to_ablock (p2, A2, 16400)); split; [exact IN2B| cbn; lia]|].
      intros Xa. destruct (XH x Xa) as [Hr|[Hr|[[_ Hr]|Hr]]]; [exact (ND Hr)| lia| lia| pose proof (HKI x Hr); lia].
    - (* AU: the shadow of the stack at and above sp (aclient_addr's shadow of [ATOP, 2^47)) *)
      intros x Hx. unfold ARM_STACK_A in *. apply ZP.
      + rewrite shadow_of_div. unfold SHB. clear - Hx AH AL ALO ALS ESPn. Z.div_mod_to_equations. lia.
      + right; right; right. exists x. split; [left; lia| symmetry; apply A_sitesA.shad_shadow_of].
      + apply XNS. lia.
  Qed.

  (** [a2_lib_zcA]: the library's representation rides through the call (LibRepA.ll_frame_sA: the library blocks,
      the arena, dsl.c's allocator statics and the blocks' shadow are kept; ll_vmA: only the tick counter moved) *)
  Lemma a2_lib_zcA : forall (F : actxA) RNG RNG' (s s' : PStateA) (m m' : mem) (d d' : DS) ps LA LBL
      (LA0 : list ablk3) (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 dlen slc : Z),
    actx_okA F -> ac_s1 F = ac_sp F ->
    AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m ->
    AHEAPa (ac_L F) RNG' (psa_m s') (LBa F LA LBL) m' ->
    LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] -> 0 <= dlen <= 16384 ->
    (slc = ac_fr F + 96 \/ slc = 0) ->
    (forall a, 0 <= a < 2^64 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) (ac_s1 F) a ->
       ~ ZcStmtA.zcXA (A2 + 16) dlen (ac_fr F + 64) slc a -> rk2 m m' a) ->
    LIB m d ps LA LBL -> arena_blocks_ofA d LA ->
    d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d -> d_arena d' = d_arena d ->
    LIB m' d' ps LA LBL.
  Proof.
    intros F RNG RNG' s s' m m' d d' ps LA LBL LA0 p1 p2 p3 p4 A1 A2 A3 A4 dlen slc AOK ESP HP HP' ELA DLR SLCZ ZP LR AR
           Eh Et Eb Ea.
    destruct (a2_zkeepsA F RNG s m m' LA LBL LA0 p1 p2 p3 p4 A1 A2 A3 A4 dlen slc AOK ESP HP ELA DLR SLCZ ZP)
      as (_ & _ & _ & KI & KB & _).
    assert (TL2 : In (p2, A2, 16400) (scr_tailA LA)).
    { unfold scr_tailA. rewrite ELA, length_app. cbn [length].
      replace (length LA0 + 4 - 3)%nat with (S (length LA0)) by lia.
      rewrite skipn_app, skipn_all2 by lia. replace (S (length LA0) - length LA0)%nat with 1%nat by lia. cbn. tauto. }
    assert (NB : forall b, In b (lib_arenaA LA ++ LBL) -> to_ablock b <> to_ablock (p2, A2, 16400)).
    { intros b Hb E. apply (scr_neqA AI _ _ _ F LA LBL m (p2, A2, 16400) (to_ablock b) HP TL2).
      - apply in_or_app; left. apply in_map. apply in_or_app; right. exact Hb.
      - symmetry. exact E. }
    assert (INB : forall b, In b (lib_arenaA LA ++ LBL) -> In b (ac_lb F ++ LA ++ LBL)).
    { intros b Hb. apply in_or_app; right. apply in_app_or in Hb as [Hb|Hb].
      - apply in_or_app; left. exact (In_lib_arenaA b LA Hb).
      - apply in_or_app; right. exact Hb. }
    eapply (LibRepA.ll_vmA _ _ LibRepFullA.lib_lawsA_full); [| exact Eh| exact Et| exact Eb| exact Ea].
    eapply (LibRepA.ll_frame_sA _ _ LibRepFullA.lib_lawsA_full); [exact LR| | exact AR].
    intros a Ha [(b & Hb & Hr)|[(b & Hb & Hr)|[Hs|[Hs|(a' & [(b & Hb & Hr)|(b & Hb & Hr)] & ->)]]]].
    - exact (KB b a (INB b (in_or_app _ _ _ (or_intror Hb))) (NB b (in_or_app _ _ _ (or_intror Hb))) Hr).
    - exact (KB b a (INB b (in_or_app _ _ _ (or_introl Hb))) (NB b (in_or_app _ _ _ (or_introl Hb))) Hr).
    - apply KI; [unfold A_DSLC_LO, A_DSLC_HI; lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK; lia].
    - apply KI; [unfold A_DSLC_LO, A_DSLC_HI; lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK; lia].
    - destruct b as [[p A] k]. unfold ab3_addr, ab3_size in Hr. cbn [fst snd] in Hr.
      assert (IN : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A k) (LBa F LA LBL))
        by (apply (In_LBa_l F LA LBL (p, A, k)); exact (INB _ (in_or_app _ _ _ (or_intror Hb)))).
      destruct (A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p A k a' HP IN HP' IN Hr) as [E W].
      split; [exact E| intros _; exact W].
    - destruct b as [[p A] k]. unfold ab3_addr, ab3_size in Hr. cbn [fst snd] in Hr.
      assert (IN : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A k) (LBa F LA LBL))
        by (apply (In_LBa_l F LA LBL (p, A, k)); exact (INB _ (in_or_app _ _ _ (or_introl Hb)))).
      destruct (A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p A k a' HP IN HP' IN Hr) as [E W].
      split; [exact E| intros _; exact W].
  Qed.

  (** sc_out's payload size, split at dlen (lia does not see through the 16384 nat literal: its Z value by computation) *)
  Lemma n16_2A : Z.of_nat 16384 = 16384.
  Proof. reflexivity. Qed.
  Lemma dln16_2A : forall dlen, 0 <= dlen <= 16384 -> (Z.to_nat dlen <= 16384)%nat.
  Proof. intros dlen H. apply Nat2Z.inj_le. rewrite Z2Nat.id by lia. rewrite n16_2A. lia. Qed.
  Lemma len3_2A : forall (lo : nat) (dlen : Z), 0 <= Z.of_nat lo <= dlen -> dlen <= 16384 ->
    (lo + (Z.to_nat (dlen - Z.of_nat lo) + (16384 - Z.to_nat dlen)))%nat = 16384%nat.
  Proof.
    intros lo dlen H1 H2. pose proof (dln16_2A dlen ltac:(lia)) as DLn.
    apply Nat2Z.inj. rewrite !Nat2Z.inj_add, (Nat2Z.inj_sub _ _ DLn), !Z2Nat.id by lia. rewrite n16_2A. lia.
  Qed.

  (** [a2_scr_zcA]: the scratch blocks after the call: sc_out's payload is the output, the bytes the call left, then
      the untouched rest; every other cell is kept *)
  Lemma a2_scr_zcA : forall (F : actxA) RNG (s : PStateA) (m m' : mem) (d d' : DS) LA LBL (LA0 : list ablk3)
      (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 dlen slc : Z) (out : list Z) (junk' : list byte),
    actx_okA F -> ac_s1 F = ac_sp F ->
    AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m ->
    LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] -> 0 <= dlen <= 16384 ->
    (slc = ac_fr F + 96 \/ slc = 0) ->
    (forall a, 0 <= a < 2^64 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) (ac_s1 F) a ->
       ~ ZcStmtA.zcXA (A2 + 16) dlen (ac_fr F + 64) slc a -> rk2 m m' a) ->
    scratch_okA m d LA -> d_t d' = d_t d -> zlength out <= dlen ->
    rw_cells psegs m' (A2 + 16) [CB (length out) (to_bytes out); CB (Z.to_nat (dlen - zlength out)) junk'] ->
    scratch_okA m' d' LA.
  Proof.
    intros F RNG s m m' d d' LA LBL LA0 p1 p2 p3 p4 A1 A2 A3 A4 dlen slc out junk' AOK ESP HP ELA DLR SLCZ ZP SCR Et OL DST.
    destruct (a2_zkeepsA F RNG s m m' LA LBL LA0 p1 p2 p3 p4 A1 A2 A3 A4 dlen slc AOK ESP HP ELA DLR SLCZ ZP)
      as (_ & _ & _ & KI & KB & K2).
    destruct SCR as (Z1 & Z2 & Z3 & Z4 & LA0' & q1 & q2 & q3 & q4 & B1 & B2 & B3 & B4 & j1 & j2 & j3 & ELA' & CIN & COUT
                     & CDICT & CWIN & J1 & J2 & J3).
    pose proof ELA' as E'. rewrite ELA in E'.
    destruct (tail4_2A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E') as (_ & _ & <- & <-).
    assert (IN1 : In (q1, B1, 8208) (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; rewrite ELA'; apply in_or_app; right; cbn; tauto).
    assert (IN3 : In (q3, B3, 32784) (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; rewrite ELA'; apply in_or_app; right; cbn; tauto).
    (* sc_out's payload: the output and the call's leftover bytes, then the rest of j2 *)
    pose proof (dln16_2A dlen DLR) as DLn.
    destruct (rw_cells_split_CBA m (A2 + 16) 16384 (Z.to_nat dlen) j2 DLn J2)
      as [_ JR].
    assert (JR' : rw_cells psegs m' (A2 + 16 + Z.of_nat (Z.to_nat dlen))
                    [CB (16384 - Z.to_nat dlen) (skipn (Z.to_nat dlen) j2)]).
    { apply (cells_rk2 m m' _ _ JR). intros x Hx. cbn [cells_size csize] in Hx.
      rewrite Nat.add_0_r, (Nat2Z.inj_sub _ _ DLn), n16_2A, Z2Nat.id in Hx by lia. apply K2; lia. }
    assert (CS1 : Z.of_nat (cells_size [CB (length out) (to_bytes out); CB (Z.to_nat (dlen - zlength out)) junk'])
                  = Z.of_nat (Z.to_nat dlen)) by (cbn [cells_size csize]; zl2c; lia).
    assert (DST' : rw_cells psegs m' (A2 + 16)
                     ([CB (length out) (to_bytes out); CB (Z.to_nat (dlen - zlength out)) junk']
                      ++ [CB (16384 - Z.to_nat dlen) (skipn (Z.to_nat dlen) j2)])).
    { apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m' (A2 + 16) _ _)).
      split; [exact DST| rewrite CS1; exact JR']. }
    pose proof DST' as [[W _] _]. cbn [cells_wf cell_wf app] in W. destruct W as (W1 & W2 & W3 & _).
    assert (NE1 : to_ablock (q1, B1, 8208) <> to_ablock (p2, A2, 16400)).
    { intros E. apply (f_equal OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size) in E. cbn in E. lia. }
    assert (NE3 : to_ablock (q3, B3, 32784) <> to_ablock (p2, A2, 16400)).
    { intros E. apply (f_equal OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size) in E. cbn in E. lia. }
    unfold scratch_okA. rewrite Et. split; [exact Z1|]. split; [exact Z2|]. split; [exact Z3|]. split; [exact Z4|].
    exists LA0', q1, p2, q3, q4, B1, A2, B3, B4, j1, (to_bytes out ++ junk' ++ skipn (Z.to_nat dlen) j2), j3.
    split; [exact ELA'|].
    split.
    { apply (cells_rk2 m m' _ _ CIN). intros x Hx. cbn [cells_size csize] in Hx.
      apply KI; [unfold A_DSLC_LO, A_DSLC_HI; lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK; lia]. }
    split.
    { apply (cells_rk2 m m' _ _ COUT). intros x Hx. cbn [cells_size csize] in Hx.
      apply KI; [unfold A_DSLC_LO, A_DSLC_HI; lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK; lia]. }
    split.
    { apply (cells_rk2 m m' _ _ CDICT). intros x Hx. cbn [cells_size csize] in Hx.
      apply KI; [unfold A_DSLC_LO, A_DSLC_HI; lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK; lia]. }
    split.
    { apply (cells_rk2 m m' _ _ CWIN). intros x Hx. cbn [cells_size csize] in Hx.
      apply KI; [unfold A_DSLC_LO, A_DSLC_HI; lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK; lia]. }
    split.
    { apply (cells_rk2 m m' _ _ J1). intros x Hx. cbn [cells_size csize] in Hx.
      rewrite Nat.add_0_r in Hx. change (Z.of_nat 8192) with 8192 in Hx.
      apply (KB (q1, B1, 8208) x IN1 NE1). unfold ab3_addr, ab3_size. cbn [fst snd]. lia. }
    split.
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.InitMem.rw_cells_recast; [exact DST'| | |].
      - cbn [cells_wf cell_wf]. split; [| exact I]. rewrite !length_app, W1, W2, W3. zl2c. apply len3_2A; lia.
      - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. reflexivity.
      - cbn [cells_size csize app]. rewrite !Nat.add_0_r. zl2c. symmetry. apply len3_2A; lia. }
    { apply (cells_rk2 m m' _ _ J3). intros x Hx. cbn [cells_size csize] in Hx.
      rewrite Nat.add_0_r in Hx. change (Z.of_nat 32768) with 32768 in Hx.
      apply (KB (q3, B3, 32784) x IN3 NE3). unfold ab3_addr, ab3_size. cbn [fst snd]. lia. }
  Qed.

  (** sc_in's and sc_out's pointer cells and sc_out's payload, at the names of a decomposition of the list *)
  Lemma a2_scr_outA : forall (m : mem) (d : DS) LA (LA0 : list ablk3) (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 : Z),
    scratch_okA m d LA -> LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] ->
    rw_cells psegs m AddrAU.d_sc_out [C8 (wz (A2 + 16))] /\ rw_cells psegs m AddrAU.d_sc_in [C8 (wz (A1 + 16))]
    /\ exists j2, rw_cells psegs m (A2 + 16) [CB 16384 j2].
  Proof.
    intros m d LA LA0 p1 p2 p3 p4 A1 A2 A3 A4 SCR ELA.
    destruct SCR as (_ & _ & _ & _ & LA0' & q1 & q2 & q3 & q4 & B1 & B2 & B3 & B4 & j1 & j2 & j3 & ELA' & CIN & COUT
                     & _ & _ & _ & J2 & _).
    rewrite ELA in ELA'. destruct (tail4_2A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ELA') as (<- & <- & <- & <-).
    split; [exact COUT|]. split; [exact CIN| exists j2; exact J2].
  Qed.

  (** the D-state after the call: only the tick counter moved, by at most ZC_TICKS_A *)
  Lemma a2_room_zcA : forall (d00 d : DS) K, arm_room d00 -> mf K d00 d -> K <= 50 -> d_alloc_n d + ZcStmtA.ZC_TICKS_A < 2^31.
  Proof.
    intros d00 d K (R1 & R2 & R3) MF HK. pose proof (mf_alloc_n _ _ _ MF) as MA.
    unfold ARM_TICKS_MAX, ZcStmtA.ZC_TICKS_A in *. lia.
  Qed.

  Lemma a2_dpost_zcA : forall (d00 d d' : DS) K,
    dinv d -> arm_room d00 -> mf K d00 d -> 0 <= K <= 50 -> d_pc d <= d_fe d ->
    d' = sd_alloc_n d (d_alloc_n d') -> d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZcStmtA.ZC_TICKS_A ->
    dinv d' /\ mf (K + 5) d00 d' /\ d_out_bytes d' + 478 < 2^63.
  Proof.
    intros d00 d d' K DI (R1 & R2 & R3) MF HK PCFE ED AN.
    pose proof (mf_alloc_n _ _ _ MF) as MA. pose proof (mf_out_bytes _ _ _ MF) as MO.
    unfold ARM_TICKS_MAX, ARM_OUT_MAX, ARM_NOTES_MAX, ZcStmtA.ZC_TICKS_A in *.
    split; [| split].
    - rewrite ED. destruct DI as [W L Ar H00 HBY HID]. destruct W; constructor; [constructor| | | | |]; cbn in *; try assumption;
        try lia.
      eapply ids_ok_mono; [exact HID| lia].
    - apply (mf_trans K 5 d00 d d'); [exact MF| | lia| lia].
      rewrite ED. constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
    - rewrite ED. cbn. lia.
  Qed.

  (* ===================================================================== *)
  (** after the call, and the walk through the call                         *)
  (* ===================================================================== *)
  (** the laws A1_zcloseA's close reads (      's A1_callA's words) *)
  Let GS_ACI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_gs_frame _ _ LAWS.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  Let ACI_AUXV := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_auxv _ _ LAWS.
  Let ACI_FILE := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_file _ _ LAWS.
  Let ACI_BUF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_buf _ _ LAWS.
  Let ACI_SSP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_ssp _ _ LAWS.
  Let ACI_BUFH := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_bufh _ _ LAWS.
  Let ACI_RSEG := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_rseg _ _ LAWS.
  (** the arm's globals' shadow predicate gives inflate's image premise (ZcStmtA's Section variable INF_IMG): an
      image premise of the library record; discharged at the instance by the identity (            's words) *)
  Hypothesis GS_INFIMG : forall m, glob_shzA m -> INF_IMG m.
  (** unit-d's one-shot contracts (uncompress2 / uncompress among them) *)
  Hypothesis ZCL : ZcStmtA.zc_libDA AI RESV INF_IMG.

  (** [a2A_callpostA]: AFTER THE CALL, as FACTS (no instruction is stepped) *)
  Lemma a2A_callpostA : forall (F : actxA) (RNG RNG' : footprint) (m00 m : mem) (d00 d d' : DS)
      (s s' : PStateA) (c : vmc) (LA LBL : list ablk3) (errv : word) (dlen slc K : Z)
      (LA0 : list ablk3) (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 : Z) (frame : list cell)
      (ra gp s0 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (rcv : Z) (out : list Z) (dlen' slen' : Z) (ms' : machine_state),
    actx_okA F -> ac_s1 F = ac_sp F ->
    MemInvAo LIB LibRepA.hpA AI glob_shzA F RNG d s m c LA LBL errv ->
    LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] ->
    rw_cells psegs m (ac_s1 F) frame -> Z.of_nat (cells_size frame) <= 536 /\ ac_s1 F + 536 <= 2^47 ->
    presFA AI F (winArmA F) m00 m ->
    0 <= dlen <= 16384 -> (slc = ac_fr F + 96 \/ slc = 0) ->
    dinv d -> arm_room d00 -> mf K d00 d -> 0 <= K <= 50 -> d_pc d <= d_fe d ->
    ZcStmtA.zc_postuA AI ra (wz (ac_s1 F)) gp (wz RATP_A) s0 (wz (ac_s1 F)) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      (ac_L F) RNG d s (ac_lb F ++ LA) LBL (ac_fk F) m (ac_lo F) (A2 + 16) dlen (ac_fr F + 64) slc
      rcv out dlen' slen' d' s' RNG' ms' ->
    exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR1 : bvmap 5 word) (fc1 : bv 32)
           (m1 : mem) (errv1 : word),
      ms' = MS (mkR ra (wz (ac_s1 F)) gp (wz RATP_A) t0' t1' t2' s0 (wz (ac_s1 F)) (wz rcv) a1' a2' a3' a4' a5' a6' a7'
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
               FR1 (ret_pc ra) fc1 None m1 (seg_rom psegs)
      /\ frm0 fc1
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
      /\ MemInvAo LIB LibRepA.hpA AI glob_shzA F RNG' d' s' m1 c LA LBL errv1
      /\ rw_cells psegs m1 (ac_s1 F) frame
      /\ presFA AI F (winArmA F) m00 m1
      /\ (forall cl bA bn x, In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake cl) bA bn) (ac_fk F) ->
            bA <= x < bA + bn -> ~ (ac_fr F + 64 <= x < ac_fr F + 72) -> ~ (slc <> 0 /\ slc <= x < slc + 8) -> rk2 m m1 x)
      /\ (forall cl bA bn a', In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake cl) bA bn) (ac_fk F) ->
            bA <= a' < bA + bn -> rk2 m m1 (shadow_of a'))
      /\ (forall x, ac_s1 F <= x < 2^47 -> rk2 m m1 x /\ rk2 m m1 (shadow_of x))
      /\ rw_cells psegs m1 (ac_fr F + 64) [C8 (wz dlen')]
      /\ (slc <> 0 -> rw_cells psegs m1 slc [C8 (wz slen')])
      /\ rw_cells psegs m1 AddrAU.d_sc_out [C8 (wz (A2 + 16))]
      /\ bytes_at psegs m1 (A2 + 16) (to_bytes out)
      /\ zlength out <= dlen /\ Forall (fun b => 0 <= b < 256) out /\ -2^31 <= rcv < 2^31
      /\ (rcv = 0 -> dlen' = zlength out) /\ 0 <= dlen' <= dlen /\ 0 <= slen' < 2^64
      /\ dinv d' /\ mf (K + 5) d00 d' /\ d_out_bytes d' + 478 < 2^63
      /\ d_prog d' = d_prog d /\ d_pc d' = d_pc d /\ d_fe d' = d_fe d.
  Proof.
    intros F RNG RNG' m00 m d00 d d' s s' c LA LBL errv dlen slc K LA0 p1 p2 p3 p4 A1 A2 A3 A4 frame
           ra gp s0 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rcv out dlen' slen' ms'
           AOK ESP MO ELA FRC FSZ PR0 DLR SLCZ DI ROOM MF K0 PCFE PO.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ESP as ESPn.
    assert (VE : V_A F = ac_fr F + 480) by reflexivity.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RTC & SZS & SW & SZV & GLOB & VH & PEN).
    fold (LBa F LA LBL) in HP.
    unfold ZcStmtA.zc_postuA in PO.
    destruct PO as (FPLE1 & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR1 & fc1
                    & m1 & junk' & -> & FRM1 & ED1 & AN1 & HP1 & SO1 & AEF1 & MI1 & RT1 & (errv1 & ERR1) & ST1 & SZ1 & ZP
                    & Answer).
    apply Output.receive in Answer.
    destruct Answer as (OL & OB & DST1 & DLC1 & SLC1 & _ & RCR & EDL & DLR' & SLR).
    cbn [Output.length_fact] in EDL.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.unsigned_lit in ST1, ZP by (unfold ARM_STACK_A in *; lia).
    assert (HP1' : AHEAPa (ac_L F) RNG' (psa_m s') (LBa F LA LBL) m1) by (rewrite <- app_assoc in HP1; exact HP1).
    assert (ZP' : forall a, 0 <= a < 2^64 ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) (ac_s1 F) a ->
              ~ ZcStmtA.zcXA (A2 + 16) dlen (ac_fr F + 64) slc a -> rk2 m m1 a).
    { intros a Ha HC NX. unfold rk2. apply ZP; [exact Ha| rewrite <- app_assoc; exact HC| exact NX]. }
    destruct (a2_zkeepsA F RNG s m m1 LA LBL LA0 p1 p2 p3 p4 A1 A2 A3 A4 dlen slc AOK ESP HP ELA DLR
                SLCZ ZP') as (KS & KF & KFS & KI & KB & K2 & KSH).
    (* ---- the D-state ---- *)
    destruct (a2_dpost_zcA d00 d d' K DI ROOM MF K0 PCFE ED1 AN1) as (DI1 & MF1 & OB1).
    assert (E1 : d_h d' = d_h d /\ d_t d' = d_t d /\ d_blocks d' = d_blocks d /\ d_arena d' = d_arena d
                 /\ d_prog d' = d_prog d /\ d_cfg d' = d_cfg d /\ d_pc d' = d_pc d /\ d_fe d' = d_fe d)
      by (rewrite ED1; repeat split; reflexivity).
    destruct E1 as (Eh1 & Et1 & Eb1 & Ea1 & Ep1 & Ec1 & Epc1 & Efe1).
    (* ---- the opened invariant after the call ---- *)
    assert (LR1 : LIB m1 d' (pws c) LA LBL)
      by exact (a2_lib_zcA F RNG RNG' s s' m m1 d d' (pws c) LA LBL LA0 p1 p2 p3 p4 A1 A2 A3 A4 dlen
                  slc AOK ESP HP HP1' ELA DLR SLCZ ZP' LR (arena_chain_blocks_ofA _ _ _ _ CH) Eh1 Et1 Eb1 Ea1).
    assert (SCR1 : scratch_okA m1 d' LA)
      by exact (a2_scr_zcA F RNG s m m1 d d' LA LBL LA0 p1 p2 p3 p4 A1 A2 A3 A4 dlen slc out junk'
                  AOK ESP HP ELA DLR SLCZ ZP' SCR Et1 OL DST1).
    assert (TL2 : In (p2, A2, 16400) (scr_tailA LA)).
    { unfold scr_tailA. rewrite ELA, length_app. cbn [length].
      replace (length LA0 + 4 - 3)%nat with (S (length LA0)) by lia.
      rewrite skipn_app, skipn_all2 by lia. replace (S (length LA0) - length LA0)%nat with 1%nat by lia. cbn. tauto. }
    (* the library's frame rule at the exact zcXA gives the close's at ONE window (ac_fr F + 64, 40) *)
    assert (ZPW : forall a, 0 <= a < 2^64 ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) (ac_s1 F) a ->
              ~ A1_zcloseA.zcX1 (A2 + 16) dlen (ac_fr F + 64) 40 a ->
              m1 (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m1 (Mem.wa a) <> None)).
    { intros a Ha HC NX. apply (ZP' a Ha HC). intros Xa. apply NX. unfold A1_zcloseA.zcX1.
      destruct Xa as [X|[X|[[NZ X]|[X|X]]]];
        [ left; exact X | right; left; lia | right; left; clear - SLCZ NZ X; lia
        | right; right; left; exact X | right; right; right; exact X ]. }
    assert (MO1 : MemInvAo LIB LibRepA.hpA AI glob_shzA F RNG' d' s' m1 c LA LBL errv1).
    { eapply (A1_zcloseA.minvc_close_zcA_fpk LIB LibRepA.hpA AI glob_shzA LAWS ACI_GOTSTD ACI_STDC LIB F RNG RNG' d d' s s' m m1 c LA LBL errv errv1 (ac_s1 F) (A2 + 16) dlen
                (ac_fr F + 64) 40 (p2, A2, 16400));
        [ exact AOKs | exact MO | unfold ARM_STACK_A in *; lia | lia | exact FPLE1 | exact ZPW | exact TL2
        | unfold ab3_addr; cbn; lia | unfold ab3_addr, ab3_size; cbn; lia
        | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS; lia | rewrite VE; lia
        | exact HP1' | exact SO1 | exact AEF1 | exact MI1 | exact RT1 | exact ST1 | exact ERR1 | exact SCR1
        | rewrite ED1; exact REL | exact (di_wf _ DI1) | exact Ea1 | exact Ep1 | exact Ec1 | exact LR1 ]. }
    (* ---- what the tail reads, at m1 ---- *)
    assert (FRC1 : rw_cells psegs m1 (ac_s1 F) frame).
    { apply (cells_rk2 m m1 _ _ FRC). intros x Hx. apply KS. destruct FSZ as [FSZ1 FSZ2]. unfold ARM_STACK_A in *. lia. }
    assert (PR1 : presFA AI F (winArmA F) m00 m1).
    { eapply (A_hsiteA.presFA_transA AI F); [exact PR0|].
      exact (a2_presF_zcA F RNG RNG' s s' m m1 LA LBL LA0 p1 p2 p3 p4 A1 A2 A3 A4 dlen slc AOK ESP HP HP1'
               ELA DLR SLCZ ZP'). }
    destruct (a2_scr_outA m d LA LA0 p1 p2 p3 p4 A1 A2 A3 A4 SCR ELA) as (SCO & _ & _).
    assert (SCO1 : rw_cells psegs m1 AddrAU.d_sc_out [C8 (wz (A2 + 16))]).
    { apply (cells_rk2 m m1 _ _ SCO). intros x Hx. cbn [cells_size csize] in Hx.
      apply KI; [unfold A_DSLC_LO, A_DSLC_HI; lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK; lia]. }
    assert (OUT1 : bytes_at psegs m1 (A2 + 16) (to_bytes out)).
    { pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m1 (A2 + 16)
                           [CB (length out) (to_bytes out)] [CB (Z.to_nat (dlen - zlength out)) junk']) DST1) as [D1 _].
      destruct D1 as [[_ B] _]. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B. exact B. }
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR1, fc1, m1, errv1.
    split; [reflexivity|]. split; [exact FRM1|]. split; [exact FPLE1|]. split; [exact MO1|]. split; [exact FRC1|].
    split; [exact PR1|]. split; [exact KF|]. split; [exact KFS|].
    split; [intros x Hx; split; [exact (KS x Hx)| exact (KSH x Hx)]|]. split; [exact DLC1|]. split; [exact SLC1|].
    split; [exact SCO1|]. split; [exact OUT1|]. split; [exact OL|]. split; [exact OB|]. split; [exact RCR|].
    split; [exact EDL|]. split; [exact DLR'|]. split; [exact SLR|].
    split; [exact DI1|]. split; [exact MF1|]. split; [exact OB1|].
    split; [exact Ep1|]. split; [exact Epc1| exact Efe1].
  Qed.

  (** [a2A_callwalkA]: THE CALL OF ARM 2, FROM THE HEAD's CALL POINT TO THE JOIN (CPS) *)
  Lemma a2A_callwalkA : forall (F : actxA) (RNG : footprint) (m00 m : mem) (d00 d : DS) (s : PStateA) (c : vmc)
      (LA LBL : list ablk3) (errv : word) (two : bool) (dlen K : Z) (inb : list Z)
      (LA0 : list ablk3) (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 : Z) (frame : list cell)
      Q (FR : bvmap 5 word) (fc : bv 32)
      (gp s0 x5 x6 x7 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    actx_okA F -> ac_s1 F = ac_sp F -> fpA F RNG ->
    MemInvAo LIB LibRepA.hpA AI glob_shzA F RNG d s m c LA LBL errv ->
    LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] ->
    rw_cells psegs m (ac_s1 F) frame -> Z.of_nat (cells_size frame) <= 536 /\ ac_s1 F + 536 <= 2^47 ->
    presFA AI F (winArmA F) m00 m ->
    bytes_at psegs m (A1 + 16) (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb <= 8192 ->
    0 <= dlen <= 16384 ->
    rw_cells psegs m (ac_fr F + 64) [C8 (wz dlen)] ->
    rw_cells psegs m (ac_fr F + 96) [C8 (wz (zlength inb))] ->
    rw_cells psegs m (shadow_of (ac_fr F) + 8) [C1 (Z_to_bv 8 0)] ->
    rw_cells psegs m (shadow_of (ac_fr F) + 12) [C1 (Z_to_bv 8 0)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped m (shadow_of (ac_fr F) + 4) 16 ->
    dinv d -> arm_room d00 -> mf K d00 d -> 0 <= K <= 50 -> d_pc d <= d_fe d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 2 ->
    frm0 fc ->
    (forall (rcv : Z) (out : list Z) (dlen' slen' : Z) (d' : DS) (s' : PStateA) (RNG' : footprint) (m1 : mem) (errv1 : word)
            (FR1 : bvmap 5 word) (fc1 : bv 32) (y1 z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word),
       frm0 fc1 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG' ->
       MemInvAo LIB LibRepA.hpA AI glob_shzA F RNG' d' s' m1 c LA LBL errv1 ->
       rw_cells psegs m1 (ac_s1 F) frame ->
       presFA AI F (winArmA F) m00 m1 ->
       (forall cl bA bn x, In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake cl) bA bn) (ac_fk F) ->
          bA <= x < bA + bn -> ~ (ac_fr F + 64 <= x < ac_fr F + 72) -> ~ (ac_fr F + 96 <= x < ac_fr F + 104) ->
          rk2 m m1 x) ->
       (forall cl bA bn a', In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake cl) bA bn) (ac_fk F) ->
          bA <= a' < bA + bn -> rk2 m m1 (shadow_of a')) ->
       (forall x, ac_s1 F <= x < 2^47 -> rk2 m m1 x /\ rk2 m m1 (shadow_of x)) ->
       rw_cells psegs m1 (ac_fr F + 64) [C8 (wz dlen')] ->
       rw_cells psegs m1 (ac_fr F + 96) [C8 (wz (if two then slen' else zlength inb))] ->
       rw_cells psegs m1 AddrAU.d_sc_out [C8 (wz (A2 + 16))] ->
       bytes_at psegs m1 (A2 + 16) (to_bytes out) ->
       zlength out <= dlen -> Forall (fun b => 0 <= b < 256) out -> -2^31 <= rcv < 2^31 ->
       (rcv = 0 -> dlen' = zlength out) -> 0 <= dlen' <= dlen -> 0 <= (if two then slen' else zlength inb) < 2^64 ->
       dinv d' -> mf (K + 5) d00 d' -> d_out_bytes d' + 478 < 2^63 ->
       d_prog d' = d_prog d -> d_pc d' = d_pc d -> d_fe d' = d_fe d ->
       implMDA RNG' (A2_modelA.s2A_tailM RESV two (zlength inb) (rcv, out, dlen', slen') d') s' Q
         (MS (mkR y1 (wz (ac_s1 F)) gp (wz RATP_A) z5 z6 z7 s0
                  (wz (ac_s1 F)) (wz rcv) z11 z12 z13 z14 z15 z16 z17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 z28 z29 z30 z31)
             FR1 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_walk.AU_UU_RET_UNC) fc1 None m1 (seg_rom psegs))) ->
    implMDA RNG
      (bindD (ZHooksD.zliftD (T:=zt) (H:=zobj) (amallocD RESV) afreeD ZHooksD.req_zc ZHooksD.G0
                (fun hk => InflateHead.uncompress2_hm ivar_16 hk dlen inb (zlength inb)))
             (fun r => A2_modelA.s2A_tailM RESV two (zlength inb) r) d) s Q
      (MS (mkR (wz (if two then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_walk.AU_UU_RET_UNC2 else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_walk.AU_UU_RET_UNC)) (wz (ac_s1 F)) gp (wz RATP_A) x5 x6 x7 s0
               (wz (ac_s1 F)) (wz (A2 + 16)) (wz (ac_fr F + 64)) (wz (A1 + 16))
               (if two then wz (ac_fr F + 96) else wz (zlength inb)) x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (wz (if two then AddrAU.f_uncompress2 else AddrAU.f_uncompress)) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG m00 m d00 d s c LA LBL errv two dlen K inb LA0 p1 p2 p3 p4 A1 A2 A3 A4 frame Q FR fc
           gp s0 x5 x6 x7 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           AOK ESP FP MO ELA FRC FSZ PR0 INB INR INL DLR DL SL SB8 SB12 MAP16 DI ROOM MF K0 PCFE ARS SM2 FRM KC.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB0 & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof VAB as (VAB1 & SMF0 & SMF32 & ATR).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ESP as ESPn. unfold ARM_STACK_A in ALS.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RTC & SZS & SW & SZV & GLOB & VH & PEN).
    fold (LBa F LA LBL) in HP.
    destruct VFK as (cf & INF & VSZ). unfold A_V_OFF, A_V_SIZE in VSZ.
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FKF.
    (* ---- the scratch blocks: sc_in's (p1, A1, 8208), sc_out's (p2, A2, 16400) ---- *)
    assert (IN1 : In (p1, A1, 8208) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
    assert (IN2 : In (p2, A2, 16400) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
    assert (IN1L : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact IN1).
    assert (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact IN2).
    pose proof (blkA_range AI _ _ _ F LA LBL m (p1, A1, 8208) HP IN1L) as (B1K & _ & B1T).
    pose proof (blkA_range AI _ _ _ F LA LBL m (p2, A2, 16400) HP IN2L) as (B2K & _ & B2T).
    unfold ab3_addr, ab3_size in B1K, B1T, B2K, B2T. cbn [fst snd] in B1K, B1T, B2K, B2T.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B1K, B2K.
    pose proof (In_LBa_l F LA LBL _ IN1L) as IN1B. pose proof (In_LBa_l F LA LBL _ IN2L) as IN2B.
    unfold to_ablock in IN1B, IN2B. cbn [fst snd] in IN1B, IN2B.
    assert (INFB : In (FKBa cf (ac_fr F)) (LBa F LA LBL)) by (apply In_LBa_fk; exact INF).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN1B IN2B
                  ltac:(intros E; injection E; lia)) as D12.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN1B INFB
                  ltac:(discriminate)) as D1F.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN2B INFB
                  ltac:(discriminate)) as D2F.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in D12, D1F, D2F.
    destruct (a2_scr_outA m d LA LA0 p1 p2 p3 p4 A1 A2 A3 A4 SCR ELA) as (COUT & CIN & j2 & J2).
    destruct (rw_cells_split_CBA m (A2 + 16) 16384 (Z.to_nat dlen) j2
                (dln16_2A dlen DLR) J2) as [J2a _].
    (* the pad: the high half of sc_in's block size cell (      's A_ipushPA) *)
    destruct (arena_chain_cellA20 m _ _ _ p1 A1 8208 CH IN1) as (nx & CC).
    pose proof (pad0_20 m A1 nx CC) as PAD.
    assert (TK : d_alloc_n d + ZcStmtA.ZC_TICKS_A < 2^31) by exact (a2_room_zcA d00 d K ROOM MF (proj2 K0)).
    assert (SPU : bv_unsigned (wz (ac_s1 F)) = ac_s1 F)
      by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.unsigned_lit by lia; reflexivity).
    assert (AMB : amem_rng (ac_fr F) 512) by (unfold amem_rng, SHB, HIGHMEM_LO; lia).
    assert (INL4 : Z.of_nat (length inb) <= 8192) by (zl2w; exact INL).
    (* ---- the call's buffers: clients, blocks, slices ---- *)
    assert (INC : forall b, In b (ac_lb F ++ LA) -> In (to_ablock b) (map to_ablock (ac_lb F ++ LA) ++ ac_fk F))
      by (intros b Hb; apply in_or_app; left; apply in_map; exact Hb).
    assert (CLsrc : ZcStmtA.zc_clientA AI (ac_lb F ++ LA) (ac_fk F) (ac_s1 F) (A1 + 16 - 4) (zlength inb + 4)).
    { intros x Hx. right; right; left. exists (to_ablock (p1, A1, 8208)).
      split; [apply INC; apply in_or_app; right; exact IN1| cbn; zl2w; lia]. }
    assert (CLdst : ZcStmtA.zc_clientA AI (ac_lb F ++ LA) (ac_fk F) (ac_s1 F) (A2 + 16) dlen).
    { intros x Hx. right; right; left. exists (to_ablock (p2, A2, 16400)).
      split; [apply INC; apply in_or_app; right; exact IN2| cbn; lia]. }
    assert (CLF : forall o, 32 <= o -> o + 8 <= 480 ->
                  ZcStmtA.zc_clientA AI (ac_lb F ++ LA) (ac_fk F) (ac_s1 F) (ac_fr F + o) 8).
    { intros o O1 O2 x Hx. right; right; left. exists (FKBa cf (ac_fr F)).
      split; [apply in_or_app; right; exact INF| cbn; lia]. }
    assert (SLsrc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.slice_okA RNG m (A1 + 16 - 4) (zlength inb + 4)).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.slice_okA. intros P n H1 H2 H3.
      eapply (A_ksiteA.blk_factsK AI _ _ _ _ m p1 A1 8208 P n HP IN1B); zl2w; lia. }
    assert (SLdst : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.slice_okA RNG m (A2 + 16) (Z.max 1 dlen)).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.slice_okA. intros P n H1 H2 H3.
      eapply (A_ksiteA.blk_factsK AI _ _ _ _ m p2 A2 16400 P n HP IN2B); lia. }
    assert (U8 : u8ro psegs m (shadow_of (ac_fr F) + 8) [Z_to_bv 8 0]).
    { pose proof SB8 as [[_ B] _]. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B. exact B. }
    assert (U12 : u8ro psegs m (shadow_of (ac_fr F) + 12) [Z_to_bv 8 0]).
    { pose proof SB12 as [[_ B] _]. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B. exact B. }
    assert (RFS : rng RNG (shadow_of (ac_fr F)) 64)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FFRS| lia| lia]).
    assert (SL64 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.slice_okA RNG m (ac_fr F + 64) 8).
    { apply (a2_loc_sliceA RNG m (ac_fr F) 64 8 FR32 AMB (or_introl (conj eq_refl eq_refl)) U8 MAP16);
        [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FFR| lia| lia]| exact RFS]. }
    assert (SL96 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.slice_okA RNG m (ac_fr F + 96) 8).
    { apply (a2_loc_sliceA RNG m (ac_fr F) 96 12 FR32 AMB (or_intror (conj eq_refl eq_refl)) U12 MAP16);
        [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FFR| lia| lia]| exact RFS]. }
    assert (SM0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F)
                    (map to_ablock ((ac_lb F ++ LA) ++ LBL) ++ ac_fk F) 0)
      by (rewrite <- app_assoc; exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.NoteKitA.sm_free_LBa F LA LBL 0 SMF0)).
    assert (INFK : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.in_fake_listA (ac_fk F) (ac_fr F + 64) 8).
    { exists cf, (ac_fr F), (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf).
      split; [exact INF| lia]. }
    assert (INBsrc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwStmt.in_blocksA (ac_lb F ++ LA) (A1 + 16 - 4)
                       (zlength inb + 4)).
    { exists (p1, A1, 8208). split; [apply in_or_app; right; exact IN1| unfold ab3_addr, ab3_size; cbn [fst snd]; zl2w; lia]. }
    assert (INBdst : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwStmt.in_blocksA (ac_lb F ++ LA) (A2 + 16) dlen).
    { exists (p2, A2, 16400). split; [apply in_or_app; right; exact IN2| unfold ab3_addr, ab3_size; cbn [fst snd]; lia]. }
    (* the window grant's trace row (ATRACES_A): AU's ZcStmtA takes ONE row for both calls, [AMALLOC_PC;
       f_updatewindow + 0xf4] (the ASan text: four-entry rows through inflate's and uncompress2_z's records) *)
    assert (TRW : In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC; AddrAU.f_updatewindow + 0xf4]
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U (ac_L F))).
    { apply atraces_inA; [exact ATR|]. unfold ATRACES_A. cbn [In].
      repeat (first [left; reflexivity | right]). }
    assert (FR8 : (ac_fr F + 64) mod 8 = 0 /\ (ac_fr F + 96) mod 8 = 0)
      by (clear - FR32; split; Z.div_mod_to_equations; lia).
    apply A_hsiteA.implMDA_bindD_cps.
    destruct two; cbv beta iota.
    - (* ======== uncompress2(sc_out, &destLen, sc_in, &sourceLen); ra = + 0x120c, then j + 0x2ac8 (au2_s2r) ======== *)
      assert (RA2 : bv_unsigned (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_walk.AU_UU_RET_UNC2) mod 2 = 0) by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_walk.AU_UU_RET_UNC2; vm_compute; reflexivity).
      pose proof (a2A_preA F RNG d s m c LA LBL errv (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_walk.AU_UU_RET_UNC2) fc
                    AOK ESP FP MO ARS SM2 TK DI RA2 FRM) as PRE.
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono RNG _ s _).
      { eapply (ZcStmtA.zc_uncompress2A _ _ _ ZCL (ac_L F) RNG d s (ac_lb F ++ LA) LBL (ac_fk F) m
                  (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_walk.AU_UU_RET_UNC2) (wz (ac_s1 F)) gp (wz RATP_A) x5 x6 x7 s0 (wz (ac_s1 F)) x14 x15 x16 x17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc (ac_lo F)
                  (A2 + 16) (ac_fr F + 64) (A1 + 16) (ac_fr F + 96) dlen inb (firstn (Z.to_nat dlen) j2)).
        (* r2 (    ): the 42 premises one sentence each (11-15: one `; [ .. ]` sentence, 5.1 s u on r2) *)
        { exact PRE. }                                  (* zc_preA *)
        { exact (GS_INFIMG m GLOB). }                   (* inflate's image premise *)
        { exact INB. } { exact INR. } { zl2w; lia. } { lia. }      (* the source *)
        { exact PAD. }                                  (* its four zero bytes below *)
        { exact J2a. } { lia. } { lia. }                (* the destination *)
        { exact DL. } { exact (proj1 FR8). }            (* destLen's cell *)
        { exact SL. } { exact (proj2 FR8). } { lia. }   (* sourceLen's cell *)
        { rewrite SPU; exact CLsrc. } { rewrite SPU; exact CLdst. }
        { rewrite SPU; exact (CLF 64 ltac:(lia) ltac:(lia)). } { rewrite SPU; exact (CLF 96 ltac:(lia) ltac:(lia)). }
        { exact INBsrc. } { left; exact INBdst. }
        { zl2w; lia. } { lia. } { zl2w; lia. }          (* src / dst / destLen apart *)
        { lia. } { zl2w; lia. } { lia. }                (* sourceLen apart from dst, src, destLen *)
        { lia. } { lia. } { lia. } { lia. }             (* above the image *)
        { zl2w; lia. } { lia. } { lia. } { lia. }       (* below 2^47 *)
        { exact SLsrc. } { exact SLdst. } { exact SL64. } { exact SL96. }
        { exact INFK. } { exact SM0. } { exact TRW. } }
      intros [[[[rcv out] dlen'] slen'] d'] s' RNG' ms' PO. cbv beta iota delta [fst snd] in PO |- *.
      destruct (a2A_callpostA F RNG RNG' m00 m d00 d d' s s' c LA LBL errv dlen (ac_fr F + 96) K LA0 p1 p2 p3 p4 A1 A2 A3 A4
                  frame _ _ _ _ _ _ _ _ _ _ _ _ _ rcv out dlen' slen' ms'
                  AOK ESP MO ELA FRC FSZ PR0 DLR (or_introl eq_refl) DI ROOM MF K0 PCFE PO)
        as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR1 & fc1 & m1 & errv1
            & -> & FRM1 & FPK1 & MO1 & FRC1 & PR1 & KF & KFS & KSS & DLC1 & SLC1 & SCO1 & OUT1 & OL & OB & RCR & EDL & DLR'
            & SLR & DI1 & MF1 & OB1 & Ep1 & Epc1 & Efe1).
      rewrite (ret_pc_even OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_walk.AU_UU_RET_UNC2)
        by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_walk.AU_UU_RET_UNC2; vm_compute; first [reflexivity | (split; [discriminate| reflexivity])]).
      apply A_zallocA.implMDA_prefix.
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_walk.au2_s2r FR1 fc1).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
      eapply (KC rcv out dlen' slen' d' s' RNG' m1 errv1 FR1 fc1);
        [ exact FRM1 | exact FPK1 | exact MO1 | exact FRC1 | exact PR1
        | intros cl bA bn x Hb Hx N1 N2; apply (KF cl bA bn x Hb Hx N1); intros [_ Hr]; apply N2; clear - Hr; lia
        | exact KFS | exact KSS | exact DLC1 | exact (SLC1 ltac:(lia)) | exact SCO1 | exact OUT1 | exact OL | exact OB | exact RCR
        | exact EDL | exact DLR' | exact SLR | exact DI1 | exact MF1 | exact OB1 | exact Ep1 | exact Epc1 | exact Efe1 ].
    - (* ======== uncompress(sc_out, &destLen, sc_in, n); ra = + 0x2ac8, the join ======== *)
      assert (RA2 : bv_unsigned (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_walk.AU_UU_RET_UNC) mod 2 = 0) by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_walk.AU_UU_RET_UNC; vm_compute; reflexivity).
      pose proof (a2A_preA F RNG d s m c LA LBL errv (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_walk.AU_UU_RET_UNC) fc
                    AOK ESP FP MO ARS SM2 TK DI RA2 FRM) as PRE.
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono RNG _ s _).
      { eapply (ZcStmtA.zc_uncompressA _ _ _ ZCL (ac_L F) RNG d s (ac_lb F ++ LA) LBL (ac_fk F) m
                  (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_walk.AU_UU_RET_UNC) (wz (ac_s1 F)) gp (wz RATP_A) x5 x6 x7 s0 (wz (ac_s1 F)) x14 x15 x16 x17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc (ac_lo F)
                  (A2 + 16) (ac_fr F + 64) (A1 + 16) dlen inb (firstn (Z.to_nat dlen) j2)).
        (* r2 (    ): the premises one sentence each (11-15: one `; [ .. ]` sentence, 3.5 s u on r2) *)
        { exact PRE. }                                  (* zc_preA *)
        { exact (GS_INFIMG m GLOB). }                   (* inflate's image premise *)
        { exact INB. } { exact INR. } { zl2w; lia. } { lia. }      (* the source *)
        { exact PAD. }                                  (* its four zero bytes below *)
        { exact J2a. } { lia. } { lia. }                (* the destination *)
        { exact DL. } { exact (proj1 FR8). }            (* destLen's cell *)
        { rewrite SPU; exact CLsrc. } { rewrite SPU; exact CLdst. }
        { rewrite SPU; exact (CLF 64 ltac:(lia) ltac:(lia)). }
        { exact INBsrc. } { left; exact INBdst. }
        { zl2w; lia. } { lia. } { zl2w; lia. }          (* src / dst / destLen apart *)
        { lia. } { lia. } { lia. }                      (* above the image *)
        { zl2w; lia. } { lia. } { lia. }                (* below 2^47 *)
        { exact SLsrc. } { exact SLdst. } { exact SL64. }
        { exact INFK. } { exact SM0. } { exact TRW. } }
      intros [[[[rcv out] dlen'] slen'] d'] s' RNG' ms' PO. cbv beta iota delta [fst snd] in PO |- *.
      destruct (a2A_callpostA F RNG RNG' m00 m d00 d d' s s' c LA LBL errv dlen 0 K LA0 p1 p2 p3 p4 A1 A2 A3 A4
                  frame _ _ _ _ _ _ _ _ _ _ _ _ _ rcv out dlen' slen' ms'
                  AOK ESP MO ELA FRC FSZ PR0 DLR (or_intror eq_refl) DI ROOM MF K0 PCFE PO)
        as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR1 & fc1 & m1 & errv1
            & -> & FRM1 & FPK1 & MO1 & FRC1 & PR1 & KF & KFS & KSS & DLC1 & SLC1 & SCO1 & OUT1 & OL & OB & RCR & EDL & DLR'
            & SLR & DI1 & MF1 & OB1 & Ep1 & Epc1 & Efe1).
      (* sourceLen's cell is kept: the uncompress path writes no sourceLen *)
      assert (SL1 : rw_cells psegs m1 (ac_fr F + 96) [C8 (wz (zlength inb))]).
      { apply (cells_rk2 m m1 _ _ SL). intros x Hx. cbn [cells_size csize] in Hx.
        apply (KF cf (ac_fr F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf) x INF).
        (* r2 (    ): one sentence per premise (11-15: 2.6 s u as one) *)
        { clear - Hx VSZ; lia. } { clear - Hx; lia. } { intros [NZ _]; exact (NZ eq_refl). } }
      rewrite (ret_pc_even OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_walk.AU_UU_RET_UNC)
        by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_walk.AU_UU_RET_UNC; vm_compute; first [reflexivity | (split; [discriminate| reflexivity])]).
      eapply (KC rcv out dlen' slen' d' s' RNG' m1 errv1 FR1 fc1);
        [ exact FRM1 | exact FPK1 | exact MO1 | exact FRC1 | exact PR1
        | intros cl bA bn x Hb Hx N1 N2; apply (KF cl bA bn x Hb Hx N1); intros [NZ _]; exact (NZ eq_refl)
        | exact KFS | exact KSS | exact DLC1 | exact SL1 | exact SCO1 | exact OUT1 | exact OL | exact OB | exact RCR
        | exact EDL | exact DLR' | cbv beta iota; zl2w; lia
        | exact DI1 | exact MF1 | exact OB1 | exact Ep1 | exact Epc1 | exact Efe1 ].
  Qed.
End A2CallA.
