(*           EDITS (            ):      speed, proof only:                 's 4096-byte block size by conversion instead of cbn, and the same block's size in the I2wA cell lemma *)
(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* BOTH-image text Both/DUA/Zi/A_i2wKitA.v (b5 (                ), seat of             ,           ), handed in in
                         NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a twin by conversion from today's template: Require lines and module paths of bound texts
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(* pc-inflate            (                     A_i2wA took 252 s in m350, over the 240 s per-file cap): THE KIT of
   A_i2wA.inflateInit2_A, moved out of A_i2wA.v as is: the fresh z_stream in pieces, the hook-call laws (Section
   I2wA), the cell kit of the accepted exit, the shadow and carrier lemmas. A_i2wA, A_i2wKeepA and A_i2wSrepA import
   it. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface InflateState Inflate InflateCarDef InflateCarrier.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.   (* rw_cells_app *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_sitesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ZLiftSplitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_ir2Stmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_i2Stmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_irStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_iinitStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_i2F. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_irF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_i2ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_initRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiInitCellA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_i2wStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_A_i2wKitA () := KReplay.lz_vm "##>\I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z!sD/!sf24list!sF45Logic2eq!s`>3nat00C!tg<length!sF23Nat;of_num_uintK!sE16!u1%4uint01!sC27Decimal!sD%9!sD@3!sD@8!sD@1C99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees3Lib4Step8rw_cellsC:!sqZ4D17b4DUAU6DAUImg5psegsK!x6A2I!u1_5Cells4cell00K!spk5!u&B1C!z:78eq_ind_r!zx=bool00C56Stdlib5Arith8PeanoNa!z$$3leb!z?63addK!{=@2!sEA1K!tcA1C<!xed3Tr22Zi9A_i2wKitA9cb4!yk$A!ui+6Z!uj$6BinInt1Z3add!sC<6of_nat!tim;ZiInitCellA2sl!ujxpiece_cbA!#4O2!xU$2le!#4i93and!y2A6leb_le!{Ml2C!#8|?7Z_to_bv!vDw3bv4!z0z8!z0%!vDl1!uvz!#7x2!xt-!#9=@2!sD@6!s}82eq01".
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

(** the fresh z_stream in three pieces: the first 48 bytes, the five words inflateInit2_ reads (msg, state, zalloc,
    zfree, opaque), the last 24 bytes *)
Lemma fresh_splitA : forall (m : word -> option byte) pv,
  rw_cells psegs m pv A_i2wStmt.fresh_zstreamA <->
  rw_cells psegs m pv [CB 48 (repeat (Z_to_bv 8 0) 48)]
  /\ rw_cells psegs m (pv + 48) (A_iinitStmt.aii_strm 0 0 AddrAU.f_fa_zalloc_hook AddrAU.f_fa_zfree_hook 0)
  /\ rw_cells psegs m (pv + 88) [CB 24 (repeat (Z_to_bv 8 0) 24)].
Proof.
  intros m pv.
  assert (E : rw_cells psegs m pv A_i2wStmt.fresh_zstreamA <->
              rw_cells psegs m pv ([CB 48 (repeat (Z_to_bv 8 0) 48)]
                                   ++ A_iinitStmt.aii_strm 0 0 AddrAU.f_fa_zalloc_hook AddrAU.f_fa_zfree_hook 0
                                   ++ [CB 24 (repeat (Z_to_bv 8 0) 24)])).
  { split; intros H; (eapply Stdio_pure.rw_cells_recast; [exact H| | |]); cbn; repeat split; reflexivity. }
  rewrite E, !rw_cells_app. cbn [cells_size csize A_iinitStmt.aii_strm app length Nat.add].
  replace (pv + Z.of_nat 48 + Z.of_nat 40) with (pv + 88) by lia. replace (pv + Z.of_nat 48) with (pv + 48) by lia.
  reflexivity.
Qed.

(**          's cells across a store that misses them *)
Lemma aef_cells_munchA : forall W (m m' : word -> option byte) (d : DS),
  aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> munch W m m' -> wmono psegs m m' ->
  (forall X n, (PAEF_BLOCK <= X /\ X + n <= PAEF_BLOCK + 24) \/ (PAEF_EXT <= X /\ X + n <= PAEF_EXT + 4096) -> disjoint_from W X n) ->
  aef_cells psegs PAEF_BLOCK PAEF_EXT m' d.
Proof.
  intros W m m' d (A1 & A2 & A3 & (rest & RL & A4)) MU WM DJ.
  split; [eapply rw_cells_transport; [exact A1| exact MU| exact WM| apply DJ; left; cbn; lia]|].
  split; [eapply rw_cells_transport; [exact A2| exact MU| exact WM| apply DJ; left; cbn; lia]|].
  split; [eapply rw_cells_transport; [exact A3| exact MU| exact WM| apply DJ; left; cbn; lia]|].
  (*                speed, proof only: the 4096-byte block's size by conversion (a bare cbn took 2.7 s u) *)
  exists rest. split; [exact RL|]. eapply rw_cells_transport; [exact A4| exact MU| exact WM| apply DJ; right;
    lazymatch goal with |- context [Z.of_nat (cells_size ?cs)] => change (Z.of_nat (cells_size cs)) with 4096 end; lia].
Qed.

Section I2wA.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  (** mmap-port's __asan_memset in the footprint form (inflateReset's memset, A_irF.airA_ok) *)
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.asan_memset_run6aF.

  (** zliftD's tail when the run logged nothing: the counter, the result *)
  Lemma implMDA_nolog_retA : forall {A} RNG (d : DS) s Q ms t (a : A),
    evtF psegs RNG (Q (a, sd_alloc_n d t) s RNG) ms ->
    implMDA RNG (bindD (replayD (amallocD RESV) afreeD (T:=DslZlib.zt) (H:=DslZlib.zobj) [])
                       (fun _ => bindD (modifyD (fun d0 => sd_alloc_n d0 t)) (fun _ => retD a)) d) s Q ms.
  Proof. intros A RNG d s Q ms t a H. exact H. Qed.

  (** a client address of the heap interface at SP is at or above SP, or below ATOP *)
  Lemma aclient_splitA : forall L RNG st LB (m : word -> option byte) SP a, AHEAPa L RNG st LB m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB SP a -> SP <= a \/ a < ATOP.
  Proof.
    intros L RNG st LB m SP a HP X. pose proof (@ATOP_lo rc) as AL.
    destruct X as [X|[X|[X|X]]]; [left; lia| right| right| right].
    - destruct X as (iv & Hiv & R). pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as B.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B. lia.
    - destruct X as (b & Hb & R).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP Hb) as (_ & _ & B). lia.
    - destruct X as (a' & Ha' & ->).
      assert (A47 : a' < 2^47).
      { destruct Ha' as [Ha'|[(iv & Hiv & R)|(cls & A & n & Hin & R)]]; [lia| |].
        - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as B.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B. lia.
        - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP Hin) as (_ & _ & B).
          cbn in B. lia. }
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF.
      rewrite Z.shiftr_div_pow2 by lia. Z.div_mod_to_equations. lia.
  Qed.

  Lemma aclient_lowerA : forall LB SP SP' a, SP' <= SP ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB SP a ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB SP' a.
  Proof. intros LB SP SP' a H [X|X]; [left; lia| right; exact X]. Qed.

  (** cells kept by a hook call: client addresses, off what it writes *)
  Lemma hpres_rw_cellsA : forall LB SP X (m m' : word -> option byte) A cs,
    A_hookStmt.hpresA CI LB SP X m m' -> rw_cells psegs m A cs ->
    (forall x, A <= x < A + Z.of_nat (cells_size cs) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB SP x /\ ~ X x) ->
    rw_cells psegs m' A cs.
  Proof.
    intros LB SP X m m' A cs HPR RW K. pose proof RW as [_ (W0 & W1 & _)].
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepLawsA.rw_cells_keepK; [exact RW|].
    intros x R. destruct (K x R) as [C NX]. exact (proj1 (HPR x ltac:(lia) C NX)).
  Qed.

  Lemma munch_keepA : forall W (m m' : word -> option byte) x, munch W m m' -> 0 <= x < 2^64 -> outside W x ->
    m' (Mem.wa x) = m (Mem.wa x).
  Proof. intros W m m' x MU Hx O. apply MU. rewrite Mem.wa_unsigned by lia. exact O. Qed.

  (** the shadow of a stack address is a client address *)
  Lemma shadow_clientA : forall LB SP a, ATOP <= a < 2^47 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB SP (shadow_of a).
  Proof.
    intros LB SP a Ha. right; right; right. exists a. split; [left; exact Ha|].
    unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF.
    lia.
  Qed.

  Lemma ai2A_fp_monoA : forall RNG RNG' sp pv, ITreeAU2.fp_le RNG RNG' -> A_i2Stmt.ai2A_fp RNG sp pv -> A_i2Stmt.ai2A_fp RNG' sp pv.
  Proof.
    intros RNG RNG' sp pv HL (F1 & F2 & F3 & F4).
    refine (conj _ (conj _ (conj _ _))); eapply ITreeAU2.rng_fp_le; eassumption.
  Qed.

  (** release path (              ): the same across a free (fpk). The image and the stack are zone-apart by
      numbers; the z_stream by the caller's zapart (a client block); its shadow comes back at RNG' (AI_block) *)
  Lemma ai2A_fp_fpkA : forall L RNG RNG' sp pv,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk L RNG RNG' ->
    ATOP <= sp - 80 - 144 -OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart L pv 112 -> rng RNG' (shadow_of pv) 14 ->
    A_i2Stmt.ai2A_fp RNG sp pv -> A_i2Stmt.ai2A_fp RNG' sp pv.
  Proof.
    intros L RNG RNG' sp pv K HS HZ HSH (F1 & F2 & F3 & F4).
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact K| exact F1|];
            apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart_img;
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI; lia|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact K| exact F2|];
            apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart_atop; lia|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact K| exact F3| exact HZ]| exact HSH].
  Qed.

  (** a range [pv, pv + 8 k) inside a heap block of the list: zone-apart (client memory), and its shadow in the
      footprint at the heap's RNG (AI_block) - what a caller re-supplies after a free *)
  Lemma blk_fpkA : forall L RNG st LB (m : word -> option byte) p A n pv k, AHEAPa L RNG st LB m ->
    In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n) LB ->
    A <= pv -> pv + 8 * k <= A + n -> 0 <= k ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart L pv (8 * k) /\ rng RNG (shadow_of pv) k.
  Proof.
    intros L RNG st LB m p A n pv k HP HB H1 H2 Hk.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HP HB)
      as (_ & (BK & B0 & BT & B16) & _ & BS & _).
    split.
    - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart_ablk.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk_sub; [exact BK| lia| lia].
    - eapply rng_sub; [exact BS| |];
        unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF;
        rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia.
  Qed.

  (** zliftD's tail with another result: the machine runs on from the first post to the second *)
  Lemma implMDA_retswapA : forall {A B} RNG (l : list zev) (M : DS -> DS) (a : A) (b' : B) (d : DS) s Q1 Q ms,
    implMDA RNG (bindD (replayD (amallocD RESV) afreeD (T:=DslZlib.zt) (H:=DslZlib.zobj) l)
                       (fun _ => bindD (modifyD M) (fun _ => retD a)) d) s Q1 ms ->
    (forall d' s' RNG' ms', Q1 (a, d') s' RNG' ms' -> evtF psegs RNG' (Q (b', d') s' RNG') ms') ->
    implMDA RNG (bindD (replayD (amallocD RESV) afreeD (T:=DslZlib.zt) (H:=DslZlib.zobj) l)
                       (fun _ => bindD (modifyD M) (fun _ => retD b')) d) s Q ms.
  Proof.
    intros A B RNG l M a b' d s Q1 Q ms H K.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ZLiftSplitA.implMDA_bindD_invA in H.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ZLiftSplitA.implMDA_bindD_fwdA; [exact H|].
    intros [] d1 s1 RNG1 ms1 H1. cbn [fst snd] in H1.
    change (evtF psegs RNG1 (Q1 (a, M d1) s1 RNG1) ms1) in H1.
    change (evtF psegs RNG1 (Q (b', M d1) s1 RNG1) ms1).
    eapply evtF_cut; [exact H1|]. intros ms2 HQ. exact (K _ _ _ _ HQ).
  Qed.

  (**          's cells across a call that keeps the client addresses (they lie in the image's client ranges) *)
  Lemma aef_cells_presA : forall LB SP (m m' : word -> option byte) (d : DS),
    aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> A_hookStmt.hook_ciA CI ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aheap_pres CI LB SP m m' ->
    aef_cells psegs PAEF_BLOCK PAEF_EXT m' d.
  Proof.
    intros LB SP m m' d (A1 & A2 & A3 & (rest & RL & A4)) (_ & (iv1 & Hiv1 & I1 & I2) & (iv2 & Hiv2 & J1 & J2)) PR.
    assert (K : forall X cs, rw_cells psegs m X cs ->
              (forall x, X <= x < X + Z.of_nat (cells_size cs) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI x) ->
              rw_cells psegs m' X cs).
    { intros X cs H HX. eapply (hpres_rw_cellsA LB SP (fun _ => False)); [intros a Ha HC _; exact (PR a Ha HC)| exact H|].
      intros x Hx. split; [right; left; exact (HX x Hx)| intros []]. }
    unfold PAEF_BLOCK, PAEF_EXT, PAEF_EXT_MAX in *.
    split; [apply K; [exact A1|]; intros x Hx; exists iv1; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat] in Hx;
            split; [exact Hiv1| lia]|].
    split; [apply K; [exact A2|]; intros x Hx; exists iv1; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx;
            split; [exact Hiv1| lia]|].
    split; [apply K; [exact A3|]; intros x Hx; exists iv1; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx;
            split; [exact Hiv1| lia]|].
    exists rest. split; [exact RL|]. apply K; [exact A4|]. intros x Hx. exists iv2.
    lazymatch type of Hx with context [Z.of_nat (cells_size ?cs)] => change (Z.of_nat (cells_size cs)) with 4096 in Hx end. split; [exact Hiv2| lia].
  Qed.
End I2wA.

(** the heap list with a fresh grant at its head, after the grant's free *)
Lemma lb_remove_noneA : forall p LB, ~ In p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.hb_ids LB) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.lb_remove p LB = LB.
Proof.
  intros p LB. induction LB as [|[k A' n'] LB IH]; intros H; [reflexivity|].
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.lb_remove in *.
  destruct k as [p'|c].
  - assert (NE : p' <> p) by (intros E; apply H; left; exact E).
    rewrite stdpp.list_basics.list.filter_cons_True.
    + f_equal. apply IH. intros X; apply H; right; exact X.
    + cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_kind OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.abkind_eqb].
      apply N.eqb_neq in NE. rewrite NE. exact I.
  - rewrite stdpp.list_basics.list.filter_cons_True; [f_equal; apply IH; exact H| exact I].
Qed.

Lemma m32_smallA : forall x, 0 <= x < 2^32 -> DslBytes.m32 x = x.
Proof.
  intros x Hx. unfold DslBytes.m32, DslBytes.ones32. change 4294967295 with (Z.ones 32).
  rewrite Z.land_ones by lia. apply Z.mod_small. lia.
Qed.

(** ** the cell kit of the accepted exit *)
(** close a cell goal with a fact at the same address, up to arithmetic *)
Local Ltac at_addr X := match type of X with rw_cells _ _ ?a _ => match goal with |- rw_cells _ _ ?g _ =>
                    replace g with a by lia; exact X end end.
(** a run of cells, glued from its first cell and the rest *)
Lemma glueA : forall (m : word -> option byte) A A' c cs, rw_cells psegs m A [c] -> A' = A + Z.of_nat (csize c) ->
  rw_cells psegs m A' cs -> rw_cells psegs m A (c :: cs).
Proof.
  intros m A A' c cs H1 E H2. change (c :: cs) with ([c] ++ cs). apply (proj2 (rw_cells_app psegs m A [c] cs)).
  split; [exact H1|]. cbn [cells_size]. rewrite Nat.add_0_r, <- E. exact H2.
Qed.
Lemma unglueA : forall (m : word -> option byte) A c cs, rw_cells psegs m A (c :: cs) ->
  rw_cells psegs m A [c] /\ rw_cells psegs m (A + Z.of_nat (csize c)) cs.
Proof.
  intros m A c cs H. change (c :: cs) with ([c] ++ cs) in H. apply (proj1 (rw_cells_app psegs m A [c] cs)) in H.
  cbn [cells_size] in H. rewrite Nat.add_0_r in H. exact H.
Qed.

(** the grant's bytes, a slice read as one cell (U's ZiInitU.piece_cb / cells4_val, over DAImg) *)
Definition bv4 (bs : list byte) (o : nat) : Z := bytes_le_to_Z (ZiInitCellA.sl bs o 4).
Definition bv8 (bs : list byte) (o : nat) : Z := bytes_le_to_Z (ZiInitCellA.sl bs o 8).

Lemma piece_cbA : forall (m : word -> option byte) A (bs : list byte) (o n : nat),
  rw_cells psegs m A [CB (length bs) bs] -> (o + n <= length bs)%nat ->
  rw_cells psegs m (A + Z.of_nat o) [CB n (ZiInitCellA.sl bs o n)].
Proof.
  intros m A bs o n H L.
  destruct (A_hookF.rw_cells_split_CBA m A (length bs) o bs ltac:(lia) H) as [_ H2].
  destruct (A_hookF.rw_cells_split_CBA m (A + Z.of_nat o) (length bs - o) n (skipn o bs) ltac:(lia) H2) as [H3 _].
  exact H3.
Qed.

Lemma cb4_cellA : forall (m : word -> option byte) A (bs : list byte), rw_cells psegs m A [CB 4 bs] ->
  rw_cells psegs m A [C4 (Z_to_bv 64 (bytes_le_to_Z bs))].
Proof.
  intros m A bs H. pose proof H as [[[W _] _] _].
  eapply Stdio_pure.rw_cells_recast; [exact H| cbn; tauto| |cbn; reflexivity].
  cbn [cells_bytes cbytes]. rewrite !app_nil_r. rewrite CellBridge.le4_Z_to_bv.
  rewrite <- W at 1. apply ZiInitCellA.le_roundtrip.
Qed.
Lemma cb8_cellA : forall (m : word -> option byte) A (bs : list byte), rw_cells psegs m A [CB 8 bs] ->
  rw_cells psegs m A [C8 (Z_to_bv 64 (bytes_le_to_Z bs))].
Proof.
  intros m A bs H. pose proof H as [[[W _] _] _].
  eapply Stdio_pure.rw_cells_recast; [exact H| cbn; tauto| |cbn; reflexivity].
  cbn [cells_bytes cbytes]. rewrite !app_nil_r. rewrite CellBridge.le8_Z_to_bv.
  rewrite <- W at 1. apply ZiInitCellA.le_roundtrip.
Qed.

(** fields of a 7176-byte block as the grant left them, at the zlib 1.4 offsets inflateReset writes (last, havedict,
    flags, dmax, total, head, wsize, whave, wnext, hold, bits, lencode, distcode, next, sane, back).
    zlib 1.4 (                 ): the offsets are the 1.4 ones on both sides (the mechanical relocation had moved the
    addresses and left the 1.3.1 byte indexes, which no proof closes). At 1.4 inflateInit2_ zeroes the grant, so the
    whole call (A_i2wA) does not read these any more; kept for a citer that holds a block's raw bytes *)
Lemma body_cellsA : forall (m : word -> option byte) S (body : list byte), length body = 7176%nat ->
  rw_cells psegs m S [CB 7176 body] ->
  rw_cells psegs m (S + 12) [C4 (Z_to_bv 64 (bv4 body 12))] /\ rw_cells psegs m (S + 24) [C4 (Z_to_bv 64 (bv4 body 24))]
  /\ rw_cells psegs m (S + 28) [C4 (Z_to_bv 64 (bv4 body 28))] /\ rw_cells psegs m (S + 32) [C4 (Z_to_bv 64 (bv4 body 32))]
  /\ rw_cells psegs m (S + 48) [C8 (Z_to_bv 64 (bv8 body 48))] /\ rw_cells psegs m (S + 56) [C8 (Z_to_bv 64 (bv8 body 56))]
  /\ rw_cells psegs m (S + 72) [C4 (Z_to_bv 64 (bv4 body 72))] /\ rw_cells psegs m (S + 76) [C4 (Z_to_bv 64 (bv4 body 76))]
  /\ rw_cells psegs m (S + 80) [C4 (Z_to_bv 64 (bv4 body 80))]
  /\ rw_cells psegs m (S + 96) [C8 (Z_to_bv 64 (bv8 body 96))] /\ rw_cells psegs m (S + 104) [C4 (Z_to_bv 64 (bv4 body 104))]
  /\ rw_cells psegs m (S + 120) [C8 (Z_to_bv 64 (bv8 body 120))] /\ rw_cells psegs m (S + 128) [C8 (Z_to_bv 64 (bv8 body 128))]
  /\ rw_cells psegs m (S + 160) [C8 (Z_to_bv 64 (bv8 body 160))]
  /\ rw_cells psegs m (S + 7160) [C4 (Z_to_bv 64 (bv4 body 7160))]
  /\ rw_cells psegs m (S + 7164) [C4 (Z_to_bv 64 (bv4 body 7164))].
Proof.
  ltac2:(KReplay.run1z (kr_t_A_i2wKitA ()) [] "##UEp%1p%2p'2g0000S10g000SS11g0011S12Q!s%1g001VO1O1O1S13!s/%O1S14O1g002;Q10Q11Q!sA%S15O1pB1000g002]g003;Q15!sR$3[S16g0045S17g004TS18Q15f0O2g0054S19g005SS1:g0060S1;g006NS1<Q!s1%lS1=g007JS1>!tY'!tF%?O3g007hS1@g0093S1Af3f2g00:CS1Bg00:cS1Cg00;mS1DQ1?f1!tE$=7S1EQ1CO1O3O4g00=WS1FQ17Q1?!s+$@Q1Af5f4Q1BQ1CQ1Df0f3O2Q!s\-i201npB0120f0Q!uK%2O2S1Gf1O6!si&4f3!si+Q1Gf2!sj1!t:$6g00>5S1Hg00>US1Ig00?5S1Jf0g00?LS1KQ!s%'g00?k!uw,LO2Q1?!uI$@JS1MO3S1Ng00@jf7g00BHS1Of6g00BeS1Pf1O1O2S1Qg00CES1Rf5f1Q1L!vd$D^S1Sf7f6!s;&f2Q!v0-g00F<S1TQ1Jf2Q1LO2S1Uf0O2!uw%!sN$!sK$VS1VQ16Q1HQ1If1f0O2Q1MO3Q1Tf2f1O2!y?%S1WQ1T!sF'!sU'!sG$!sU$S1X!sO%Q1XQ1Tf3f2!sa'g00G1!s`%f1n20010!s#$12!s-%0i211m!tf$1!tl%S1Y!to%Q1WpB1!s>$1!s>$Zf0Q1U!y-%3i222H0pB2122!x>&5O2f4O6O7O4i232Ho!sw$3i241!s1%!x0%N!x\&7Q1Q!x]%g00GTS1[g00H^S1\Q14g00IDS1]f5f1O2O2O1!xx/!uR%!tf$!y+&!v2%Q1Jf0Q!xp-Q1L!xn,^!xn&!vR&_g00J\f8Q1Of7Q!x_,`Q1Rf6f1Q1^O3Q1Sf8!xW$1Q1^f3!xU/Q!xP+^O2S1a!xP/YQ!vM%a!vM&!vG06O2f5!vG%!vA%!v<-_!v<&8Q1`!v<+L:S1bQ!v7'MDS1cf6!v7Cg00N\S1d!w5,Of6Q1P!v>1^!v>,eO!yg$!}7%[!t=%Q1]f5Q1e!t95Q1V!t$A!s%;e!#4E-!s$/S1f!tP=f!tP5S1g!tSDf!t',h!t'=h!t'7i!t'Dh!t',j!t'=j!t'7k!v]\!s%/j!vg9!s$,S1l!tg/!yZ&Q1cf5Q1l!tg7m!tgPl!t?5n!t?=n!t?7o!v$hnO1!s$AS1p!wi=p!tg7q!tgDp!t',r!t'=r!t'7s!t'Dr!t',t!t'=t!t'7u!vqhtO1!s$AS1v!xZ=v!tg7w!tgPv!t?5x!v$=x!t?7y!v$hxO1!s$AS1z!v$=z!tg7{!tgPz!t?5|!t?=|!t?7}!v$h!s%S|O1!s$aS1~!u_=~!u_620!u_89Q1:Q1;Q1<Q1=g00O7Q!#GF121!yr<2!#<X5S22!t4FU!t443!t4=3!t474O2S25O2S26O2S27O2S28O2S29O2S2:O2S2;O2S2<O2S2=O2S2>O2S2?O2S2@O2S2AO2f1Q1eg00P3S2B!#A`'Q1eQ!#G:'O2O2Q1dQ1gQ2Af1Q1fQ!sQ0f!sQ6iQ2@f1Q1h!sQ1h!sQ6kQ2?f1Q1j!sQ1j!sQ6mQ2>f0Q1l!sQ1lQ!#CF'!sQ+oQ2=f0Q1n!sQ1n!sQ6qQ2<f1Q1p!sQ1p!tO6sQ2;f1Q1r!sQ1r!sQ6uQ2:f1Q1t!sQ1t!sQ6wQ29f0Q1v!sQ1v!tz6yQ28f1Q1x!sQ1x!s|6{Q27f0Q1z!sQ1z!s|6}Q26f0Q1|!sQ1|!sQ520Q25f0Q1~!sQ1~!sQ62Q24f1Q21!sQ021!tz1f1Q23!sH13!sH1O4!s$?i252P8pB2125i262P4!s2$6i272H'!s2$7i281HpB0128i293LBD!s3$9i2:4body!s4$:i2;1S!s1$;!#Lc$o").
Qed.

(** the fresh z_stream's zero pieces, field by field *)
Lemma z48_cellsA : forall (m : word -> option byte) A, rw_cells psegs m A [CB 48 (repeat (Z_to_bv 8 0) 48)] ->
  rw_cells psegs m A [C8 (Z_to_bv 64 0)] /\ rw_cells psegs m (A + 8) [C4 (Z_to_bv 64 0)]
  /\ rw_cells psegs m (A + 16) [C8 (Z_to_bv 64 0)] /\ rw_cells psegs m (A + 24) [C8 (Z_to_bv 64 0)]
  /\ rw_cells psegs m (A + 32) [C4 (Z_to_bv 64 0)] /\ rw_cells psegs m (A + 40) [C8 (Z_to_bv 64 0)].
Proof.
  intros m A H.
  assert (H' : rw_cells psegs m A [C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 0);
                                   C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 0)])
    by (eapply Stdio_pure.rw_cells_recast; [exact H| cbn; repeat split; reflexivity| cbn; reflexivity| cbn; reflexivity]).
  apply unglueA in H'. destruct H' as [X0 H']. apply unglueA in H'. destruct H' as [X8 H'].
  apply unglueA in H'. destruct H' as [_ H']. apply unglueA in H'. destruct H' as [X16 H'].
  apply unglueA in H'. destruct H' as [X24 H']. apply unglueA in H'. destruct H' as [X32 H'].
  apply unglueA in H'. destruct H' as [_ X40].
  cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ] in *.
  split; [exact X0|]. split; [at_addr X8|]. split; [at_addr X16|]. split; [at_addr X24|]. split; [at_addr X32| at_addr X40].
Qed.
Lemma z24_cellsA : forall (m : word -> option byte) A, rw_cells psegs m A [CB 24 (repeat (Z_to_bv 8 0) 24)] ->
  rw_cells psegs m A [C4 (Z_to_bv 64 0)] /\ rw_cells psegs m (A + 8) [C8 (Z_to_bv 64 0)]
  /\ rw_cells psegs m (A + 16) [C8 (Z_to_bv 64 0)].
Proof.
  intros m A H.
  assert (H' : rw_cells psegs m A [C4 (Z_to_bv 64 0); CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)])
    by (eapply Stdio_pure.rw_cells_recast; [exact H| cbn; repeat split; reflexivity| cbn; reflexivity| cbn; reflexivity]).
  apply unglueA in H'. destruct H' as [X0 H']. apply unglueA in H'. destruct H' as [_ H'].
  apply unglueA in H'. destruct H' as [X8 X16]. cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ] in *.
  split; [exact X0|]. split; [at_addr X8| at_addr X16].
Qed.
Lemma aii_cellsA : forall (m : word -> option byte) A msg st zah zfh opq,
  rw_cells psegs m A (A_iinitStmt.aii_strm msg st zah zfh opq) ->
  rw_cells psegs m A [C8 (Z_to_bv 64 msg)] /\ rw_cells psegs m (A + 8) [C8 (Z_to_bv 64 st)]
  /\ rw_cells psegs m (A + 16) [C8 (Z_to_bv 64 zah)] /\ rw_cells psegs m (A + 24) [C8 (Z_to_bv 64 zfh)]
  /\ rw_cells psegs m (A + 32) [C8 (Z_to_bv 64 opq)].
Proof.
  intros m A msg st zah zfh opq H. unfold A_iinitStmt.aii_strm in H.
  apply unglueA in H. destruct H as [X0 H]. apply unglueA in H. destruct H as [X8 H].
  apply unglueA in H. destruct H as [X16 H]. apply unglueA in H. destruct H as [X24 X32].
  cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ] in *.
  split; [exact X0|]. split; [at_addr X8|]. split; [at_addr X16|]. split; [at_addr X24| at_addr X32].
Qed.

(** two words as one (the reset's stores, read back as init_rep2A's eight-byte cells) *)
Lemma c44_c8A : forall (m : word -> option byte) A (x y v : Z), rw_cells psegs m A [C4 (Z_to_bv 64 x)] ->
  rw_cells psegs m (A + 4) [C4 (Z_to_bv 64 y)] ->
  v mod 2^32 = x mod 2^32 -> (v / 2^32) mod 2^32 = y mod 2^32 -> rw_cells psegs m A [C8 (Z_to_bv 64 v)].
Proof.
  intros m A x y v H1 H2 E1 E2.
  assert (H : rw_cells psegs m A [C4 (Z_to_bv 64 x); C4 (Z_to_bv 64 y)]) by (eapply glueA; [exact H1| reflexivity| exact H2]).
  eapply Stdio_pure.rw_cells_recast; [exact H| cbn; tauto| |cbn; reflexivity].
  cbn [cells_bytes cbytes]. rewrite !app_nil_r. rewrite CellBridge.le8_Z_to_bv, !CellBridge.le4_Z_to_bv.
  assert (B1 : Z_to_le_bytes 4 v = Z_to_le_bytes 4 x)
    by (rewrite <- (Z_to_le_bytes_mod 4 v 32) by (cbn; lia); rewrite E1; apply Z_to_le_bytes_mod; cbn; lia).
  assert (B2 : Z_to_le_bytes 4 (v / 2^32) = Z_to_le_bytes 4 y)
    by (rewrite <- (Z_to_le_bytes_mod 4 (v / 2^32) 32) by (cbn; lia); rewrite E2; apply Z_to_le_bytes_mod; cbn; lia).
  rewrite A_initRepA.le8_splitA, B1, B2. reflexivity.
Qed.

(** a fresh heap block's shadow is zero over its granules (ASpKit.shz0_of_ablock_full, whose file this cone avoids) *)
Lemma shz0_of_ablockA : forall (m : word -> option byte) (A n P len : Z),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock_shadow m A n -> 0 <= A -> A + n <= 2^60 -> A mod 8 = 0 ->
  n mod 8 = 0 -> A <= P -> P + len <= A + n -> 0 < len ->
  shz0 psegs m P len.
Proof.
  intros m A n P len SB A0 AN AM NM PA PL L0.
  pose proof (nshz_pos P len ltac:(lia) L0) as Hn.
  unfold shz0, u8ro, bytes_at, shadow_of. rewrite repeat_length.
  assert (NE : Z.of_nat (nshz P len) = (P + len - 1) / 8 - P / 8 + 1)
    by (unfold nshz; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        rewrite Z2Nat.id by (Z.div_mod_to_equations; lia); reflexivity).
  rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold SHB.
  split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
  intros i Hi.
  set (g := P / 8 + Z.of_nat i - A / 8).
  assert (G0 : 0 <= g) by (subst g; Z.div_mod_to_equations; lia).
  assert (G8 : 8 * g + 8 <= n) by (subst g; Z.div_mod_to_equations; lia).
  specialize (SB g G0 ltac:(lia)).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa in SB.
  rewrite Z.shiftr_div_pow2 in SB by lia. change (2 ^ 3) with 8 in SB.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mrd, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa.
  replace (P / 8 + 2147450880 + Z.of_nat i) with (2147450880 + A / 8 + g) by (subst g; lia).
  rewrite SB. rewrite nth_error_repeat by exact Hi.
  replace (8 * g + 8 <=? n) with true by (symmetry; apply Z.leb_le; lia). reflexivity.
Qed.

Lemma z16_cellsA : forall (m : word -> option byte) A, rw_cells psegs m A [CB 16 (repeat (Z_to_bv 8 0) 16)] ->
  rw_cells psegs m A [C8 (Z_to_bv 64 0)] /\ rw_cells psegs m (A + 8) [C8 (Z_to_bv 64 0)].
Proof.
  intros m A H.
  assert (H' : rw_cells psegs m A [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)])
    by (eapply Stdio_pure.rw_cells_recast; [exact H| cbn; repeat split; reflexivity| cbn; reflexivity| cbn; reflexivity]).
  apply unglueA in H'. destruct H' as [X0 X8]. cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ] in X8. exact (conj X0 X8).
Qed.

(** a shadow-zero range across a store that only touches application memory *)
Lemma shz0_munch_amemA : forall W (m m' : word -> option byte) P len,
  shz0 psegs m P len -> munch W m m' -> Forall (fun iv => amem_rng (fst iv) (snd iv - fst iv)) W ->
  0 <= P -> P mod 8 = 0 -> 0 < len -> P + len <= 2^47 -> shz0 psegs m' P len.
Proof.
  intros W m m' P len H MU FW P0 P8 L0 PH.
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepLawsA.shz0_keepK; [exact P0| exact P8| exact L0| exact H|].
  intros a Ha.
  assert (SR : SHB <= shadow_of a < SHB + 2^44) by (unfold shadow_of; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  apply MU. rewrite Mem.wa_unsigned by (unfold SHB in SR; lia).
  clear - FW SR. induction FW as [|[l h] W' Hlh FW' IH]; cbn [outside fst snd] in *; [exact I|].
  split; [| exact IH]. unfold amem_rng, HIGHMEM_LO, SHB in *. lia.
Qed.

(** a byte of a shadow-zero range, off the image *)
Lemma shz0_byteA : forall (m : word -> option byte) P len x, shz0 psegs m P len ->
  shadow_of P <= x < shadow_of P + Z.of_nat (nshz P len) -> AddrAU.img_hi <= x < 2^64 -> m (Mem.wa x) = Some (Z_to_bv 8 0).
Proof.
  intros m P len x H R X. unfold shz0, u8ro, bytes_at in H. destruct H as (_ & _ & H). rewrite repeat_length in H.
  specialize (H (Z.to_nat (x - shadow_of P)) ltac:(lia)).
  rewrite Z2Nat.id in H by lia. replace (shadow_of P + (x - shadow_of P)) with x in H by lia.
  rewrite nth_error_repeat in H by lia.
  rewrite ref_mrd_overlay in H; [exact H|]. rewrite Mem.wa_unsigned by lia. lia.
Qed.

(** ASan's accepted windowBits: wrap and wbits in range *)
Lemma ir2_ok_rangesA : forall w, A_ir2Stmt.ir2_ok w -> 0 <= A_ir2Stmt.ir2_wrap w <= 7 /\ 0 <= A_ir2Stmt.ir2_bits w <= 15.
Proof.
  intros w [O1 O2]. unfold A_ir2Stmt.ir2_wrap, A_ir2Stmt.ir2_bits in *.
  destruct (Z.ltb_spec w 0); [lia|]. destruct (Z.ltb_spec w 48) as [H48|H48]; [| lia].
  assert (E : Z.land w 15 = w mod 16) by (change 15 with (Z.ones 4); rewrite Z.land_ones by lia; reflexivity).
  rewrite E in *. rewrite Z.shiftr_div_pow2 by lia. Z.div_mod_to_equations. lia.
Qed.

(** the accepted state's model: the carrier (U's car_init2 at a two-hook model run) *)
Lemma car_init2A : forall wb b gr, A_i2ModelA.ir2_okb wb = true ->
  InflateCarDef.CAR (A_i2ModelA.init_st2A gr b (A_ir2Stmt.ir2_wrap wb) (A_ir2Stmt.ir2_bits wb)).
Proof.
  intros wb b gr OK. apply A_i2ModelA.ir2_okb_iff in OK.
  eapply (InflateCarrier.car_init2 ivar_16 unit
            (mkHooks (fun _ _ (g : unit) => Prog.MRet (Some (b, gr), g)) (fun _ (g : unit) => Prog.MRet (tt, g)))
            (mkZCall [] 0 zstrm0) wb tt); [reflexivity|].
  rewrite A_i2ModelA.i2_splitA. unfold sbind at 1. cbn [zalloc Prog.mbind].
  unfold A_i2ModelA.i2k, sbind. cbn [fst snd].
  rewrite (A_i2ModelA.ir2_runA_ok _ (A_i2ModelA.i2s0 gr b) A_i2ModelA.i2z0 wb tt eq_refl eq_refl OK). cbn [Prog.mbind fst snd].
  (* zlib 1.4: inflateReset2 also stores the requested pair (A_i2ModelA.ir2_runA_ok) *)
  change (iset_reqbits (iset_wbits (iset_reqwrap (iset_wrap (A_i2ModelA.i2s0 gr b) (A_ir2Stmt.ir2_wrap wb))
                                                 (A_ir2Stmt.ir2_wrap wb)) (A_ir2Stmt.ir2_bits wb)) (A_ir2Stmt.ir2_bits wb))
    with (A_i2ModelA.init_pre2A gr b (A_ir2Stmt.ir2_wrap wb) (A_ir2Stmt.ir2_bits wb)).
  unfold A_i2ModelA.i2z0. rewrite A_i2ModelA.reset_init2A. reflexivity.
Qed.
