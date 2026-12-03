(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem RunConst Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import ABase AImg AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMallocTail.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU ShadowA DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Abbreviation mem := (word -> option byte).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzqLeaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SerializerGzipCellsAU.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk Arr FP RunConst Frame MState Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_vop_libA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpInv.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_ser_callS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_serfrSAU A_vnvA NoteKitA ASpKitFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZSerS GzqS GzBytesS GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ser_gz_siteSU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require RoLitSAU GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_serStrA A_serKeptA A_zallocA ShadowKitA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a CalleeI6a CalleeF6a GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AMalloc_iface.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation OOM := AddrAUS.d_gzlib____str__1.
#[local] Abbreviation EMPTY := AddrAUS.d_gzlib____str__2.
#[local] Abbreviation FB3 f := (ABase.mkABlock (ABase.ABFake 3) f (AFake_iface.fk_fsize 3)).

Local Lemma gz_literal_padding : forall a text m, RoLitSAU.ro_lit_b a text = true -> mem_inv psegsAUS m ->
  exists sl, bytes_at psegsAUS m a (GzStateP.zbytes text ++ Z_to_bv 8 0 :: sl) /\ length sl = 7%nat.
Proof.
  intros a text m H MI. unfold RoLitSAU.ro_lit_b in H.
  destruct (image_bytes psegsAUS (a + Z.of_nat (length text) + 1) 7) as [sl|] eqn:IM; [| discriminate].
  pose proof (image_bytes_length psegsAUS 7 _ _ IM) as LS.
  apply andb_prop in H as [H HI]. apply andb_prop in H as [H LO]. apply andb_prop in H as [RB _].
  apply Z.leb_le in HI, LO. exists sl. split; [|exact LS].
  apply ro_bytes_b_sound in RB.
  assert (B : bytes_at psegsAUS m a (map (Z_to_bv 8) (text ++ [0]) ++ sl)).
  { apply Mem.ro_bytes_at; [exact MI|exact LO|rewrite length_app,length_map,length_app,LS; cbn [length]; lia|exact RB]. }
  rewrite map_app, <-app_assoc in B. exact B.
Qed.

Local Definition gz_chars (LB : list ABase.ablock) (RNG : footprint) (m : mem)
    (lo r : Z) (str sl : list byte) : Prop :=
  0 < r < 2^64 /\ r + Z.of_nat (length str) + 1 + Z.of_nat (length sl) <= lo /\
  (r + Z.of_nat (length str) + 1 + Z.of_nat (length sl) <= SHB \/ HIGHMEM_LO <= r) /\
  (r + Z.of_nat (length str) + 1 + Z.of_nat (length sl) <= AddrAUS.img_hi \/ AddrAUS.img_hi <= r) /\
  A_serKeptA.ser_inblkA LB r (Z.of_nat (length str)+1) /\
  bytes_at psegsAUS m r (str ++ Z_to_bv 8 0 :: sl) /\ ~ In (Z_to_bv 8 0) str /\
  (- (r + Z.of_nat (length str) + 1)) mod 8 <= Z.of_nat (length sl) /\
  shz psegsAUS m r (Z.of_nat (length str)+1) /\ Callee6a.asan_win m r (Z.of_nat (length str)+1) /\
  rng RNG r (Z.of_nat (length str)+1+Z.of_nat (length sl)) /\ CalleeF6a.win_shad_rng RNG r (Z.of_nat (length str)+1).

Section Chars.
Context {rc : runConstT}.
Local Lemma gz_static_chars : forall F RNG m LB a text,
  fpA F RNG -> ATOP <= ac_lo F -> mem_inv psegsAUS m -> GlobShzA.glob_shz_tabA m ->
  RoLitSAU.ro_lit_b a text = true ->
  In (a,Z.of_nat (length text)+1) GlobShzA.ASAN_GLOBALS_A -> ~ GlobShzA.relro_globA a ->
  a+Z.of_nat (length text)+8 <= AddrAUS.img_hi ->
  (shadow_of AddrAUS.img_lo <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad (64*(a/64)) /\
   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad (64*((a+(Z.of_nat (length text)+1)+63)/64)) <= shadow_of AddrAUS.img_hi) ->
  exists sl, gz_chars LB RNG m (ac_lo F) a (GzStateP.zbytes text) sl.
Proof.
  intros F RNG m LB a text (_ & _ & RI & RSI & _) LO MI GS RB ROW NR PAD [SLO SHI].
  destruct (gz_literal_padding a text m RB MI) as (sl & B & LS).
  destruct (RoLitSAU.ro_lit_of_b a text RB) as (_ & _ & BY).
  destruct (GlobShzA.glob_okA m a (Z.of_nat (length text)+1) GS ROW NR) as [SH AW].
  pose proof GlobShzA.asan_globals_rowsA as ROWS. rewrite Forall_forall in ROWS.
  destruct (ROWS _ ROW) as (AL & _). cbn [fst] in AL.
  assert (I0 : 0 < AddrAUS.img_lo) by (vm_compute; easy).
  assert (IB : AddrAUS.img_hi <= SHB) by (vm_compute; easy).
  pose proof (@ATOP_lo rc) as TL. pose proof (@ATOP_hi rc) as TH.
  assert (IT : AddrAUS.img_hi <= ATOP) by (apply GzCallInstSAU.gzc_img_below).
  assert (LZ : length (GzStateP.zbytes text) = length text) by apply length_map.
  exists sl. unfold gz_chars. rewrite LS,LZ.
  split; [lia|]. split; [lia|]. split; [left;lia|]. split; [left;lia|].
  split; [left;unfold ABase.AIMG_HI;lia|]. split; [exact B|].
  split; [apply ser_gz_siteSU_proof.zbytes_nonul;exact BY|].
  split; [pose proof (Z.mod_pos_bound (- (a+Z.of_nat (length text)+1)) 8 ltac:(lia)); lia|].
  split; [exact SH|]. split; [exact AW|].
  split; [eapply rng_sub; [exact RI|lia|lia]|].
  unfold CalleeF6a.win_shad_rng. eapply rng_sub; [exact RSI|exact SLO|lia].
Qed.

Local Lemma gz_chars_strlen : forall F K SPE RNG m LB r str sl,
  spctx_okSAU F K SPE -> fpA F RNG -> mem_inv psegsAUS m ->
  stk psegsAUS m (ac_lo F) (ac_sp F-160) -> stk_shz0 psegsAUS m (ac_sp F-160) (ARM_STACK_A-160) ->
  RtCellsA.rt_cellsA m -> CalleeI6a.rt_real_slots m -> gz_chars LB RNG m (ac_lo F) r str sl ->
  A_serStrA.strlen_okA RNG m (ac_sp F-192) r str sl.
Proof.
  intros F K SPE RNG m LB r str sl CTX (RST & _ & RI & _) MI ST SZ RT RS
    (RR & L & BAND & IMG & INB & B & NONUL & PAD & SH & AW & RD & RSH).
  pose proof (proj1 CTX) as (SP32 & LA & ROOM & SABB & AB47 & _ & _ & TOP & _).
  pose proof (@ATOP_lo rc) as TL. pose proof (@ATOP_hi rc) as TH.
  assert (IT : AddrAUS.img_hi <= ATOP) by apply GzCallInstSAU.gzc_img_below.
  assert (HL : HIGHMEM_LO <= ATOP) by (unfold HIGHMEM_LO;lia).
  unfold ARM_STACK_A in ROOM. unfold A_serStrA.strlen_okA.
  split.
  { pose proof (bytes_at_rdn psegsAUS m r _ 0 (length (str ++ Z_to_bv 8 0 :: sl)) B ltac:(lia)) as H.
    rewrite Z.add_0_r in H. cbn [skipn] in H. rewrite firstn_all,length_app in H. exact H. }
  split; [exact NONUL|]. split; [exact PAD|]. split; [lia|]. split; [lia|].
  split; [exact SH|]. split; [exact AW|]. split; [exact RT|]. split; [exact RS|]. split; [exact MI|].
  unfold Callee6a.AM_STK. split; [lia|]. split; [lia|]. split.
  { unfold stk_shz0 in SZ |- *. eapply ShadowKitA.shz0_sub; [| | | | |exact SZ];
      unfold ARM_STACK_A; lia. }
  split; [eapply A_zallocA.stk_mapped; [exact ST|lia|lia|lia]|].
  split; [left;lia|]. split; [exact RI|].
  split; [eapply rng_sub; [exact RST|lia|lia]|]. exact (conj RD RSH).
Qed.
End Chars.

Section Semantic.

  Context {rc : runConstT}.
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv  : mem -> (N -> option ablk3) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst -> Prop.
  Variable gz_whinv  : mem -> (N -> option ablk3) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst -> Prop.
  Variable librep    : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable AI        : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.

  Hypothesis LR_SLOTX : SAU_ser_callS.LR_SLOTX_lawSAU gz_defrep gz_infrep gz_rhinv gz_whinv librep.

  Hypothesis TAIL8 : AMallocTail.ablock_tail8 AI.

  Local Lemma gz_msg_chars : forall F RNG m state LB f bm p g ma,
    fpA F RNG -> ATOP+4096 <= ac_lo F -> mem_inv psegsAUS m -> GlobShzA.glob_shz_tabA m ->
    AHEAP AI (ac_L F) RNG (psa_m state) (FB3 f :: LB) m ->
    (forall b id a k, bm b = Some (id,a,k) -> In (HB id a k) LB) ->
    GzStateAU.msg_okA m bm g ma -> gz_ranges g -> GzqS.gz_valid g = true -> 0 < p ->
    0 <= ma < 2^64 /\ exists str sl,
      let r := gzerror_ret OOM EMPTY p (gz_mode g) (gz_err g) ma in
      gz_chars LB RNG m (ac_lo F) r str sl /\
      (if r =? 0 then None else Some (map bv_unsigned str)) = GzqS.gz_msgstr g.
  Proof using TAIL8.
    intros F RNG m state LB f bm p g ma FP LO MI GS HA INC MSG RG VAL P0.
    assert (PZ : (p =? 0) = false) by (apply Z.eqb_neq; lia).
    assert (MODE : gz_mode_ok (gz_mode g) = true) by exact VAL.
    pose proof (GzBytesS.gz_bytes_ok_msg _ (GzBytesS.gz_ranges_bytes _ RG)) as BY.
    cbv zeta. unfold gzerror_ret,GzqS.gz_msgstr. rewrite PZ,MODE,VAL. change ZIface.Z_MEM_ERROR with (-4).
    cbn [negb]. destruct (gz_msg g) as [|b text] eqn:EM.
    - unfold GzStateAU.msg_okA in MSG. rewrite EM in MSG. subst ma. split; [lia|].
      destruct (gz_err g =? -4).

      + destruct (@gz_static_chars rc F RNG m LB OOM GzqS.gz_oom_bytes FP ltac:(lia) MI GS
          ltac:(vm_compute;reflexivity) ltac:(GlobShzA.row_in) ltac:(unfold GlobShzA.relro_globA;lia)
          ltac:(vm_compute;easy) ltac:(split;vm_compute;easy)) as (sl & C).
        exists (GzStateP.zbytes GzqS.gz_oom_bytes), sl. split; [exact C|reflexivity].
      + destruct (@gz_static_chars rc F RNG m LB EMPTY ([] : list Z) FP ltac:(lia) MI GS
          ltac:(vm_compute;reflexivity) ltac:(GlobShzA.row_in) ltac:(unfold GlobShzA.relro_globA;lia)
          ltac:(vm_compute;easy) ltac:(split;vm_compute;easy)) as (sl & C).
        exists (GzStateP.zbytes ([] : list Z)), sl. split; [exact C|reflexivity].

    - pose proof MSG as OK. unfold GzStateAU.msg_okA in OK. rewrite EM in OK.
      destruct OK as (NE & (((id & a) & k) & KEY & BASE & SIZE) & _).
      change (a = ma) in BASE. subst a. change (Z.of_nat (length text)+1 <= k) in SIZE.
      unfold GzBytesS.msg_bytes_ok in BY. rewrite ?EM in BY.
      pose proof (INC b id ma k KEY) as HIN.
      assert (IX : In (HB id ma k) (FB3 f :: LB)) by (right;exact HIN).
      pose proof (AI_block_bounds AI _ _ _ _ _ _ HA IX) as (IB & K0 & KT).
      change (AddrAUS.img_hi <= ma) in IB. change (ma+k <= ATOP) in KT.
      assert (IP : 0 < AddrAUS.img_hi) by (vm_compute;easy). pose proof (@ATOP_hi rc) as TH.
      assert (M0 : (ma =? 0) = false) by (apply Z.eqb_neq;lia).
      assert (E0 : (gz_err g =? -4) = false) by (apply Z.eqb_neq;exact NE).
      rewrite E0,M0. split; [lia|].
      destruct (gz_message_slackSAU AI TAIL8 (ac_L F) RNG (psa_m state) (FB3 f :: LB) m bm g ma b text HA
        ltac:(intros;right;eapply INC;eassumption) EM MSG) as (sl & B & LS & RD & SH).
      assert (LZ : length (GzStateP.zbytes text) = length text) by apply length_map.
      exists (GzStateP.zbytes text), sl. rewrite ?M0. split.
      + destruct (GzCallInstSAU.gzc_aheap_winA AI 0 ltac:(split;vm_compute;easy) (ac_L F) RNG (psa_m state) _ m (id,ma,k)
          ma (Z.of_nat (length text)+1) HA IX (Z.le_refl _)
          ltac:(change (ma+(Z.of_nat (length text)+1) <= ma+k);lia) ltac:(lia)) as [AW RW].
        pose proof AW as (AR & _). unfold amem_rng in AR.
        pose proof (Z.mod_pos_bound (-(ma+Z.of_nat (length text)+1)) 8 ltac:(lia)) as MB.
        unfold gz_chars. rewrite LZ. split; [lia|]. split; [lia|]. split; [lia|]. split; [right;exact IB|].
        split; [right;exists id,ma,k;split;[exact HIN|lia]|]. split; [exact B|].
        split; [apply ser_gz_siteSU_proof.zbytes_nonul;exact BY|]. split; [lia|].
        exact (conj SH (conj AW (conj RD RW))).
      + rewrite ser_gz_siteSU_proof.zbytes_unsigned; [reflexivity|].
        eapply Forall_impl; [|exact BY]. intros x HX. cbn in HX. lia.
  Qed.

  Lemma gz_semanticSAU : forall F K SPE RNG d state c i o n stream LA LBL f (m : mem),
    spctx_okSAU F K SPE -> fpA F RNG -> librep m d (pws c) LA LBL ->
    AHEAP AI (ac_L F) RNG (psa_m state) (FB3 f :: A_minvA.LBa F LA LBL) m ->
    dinv d -> (i < 16)%N -> nthN i (d_h d) h_empty = {| h_kind := K_GZ; h_p := Some o; h_n := n |} ->
    SAU_ser_callS.ser_gz_streamfSAU ZSerS.ser_gzS d o n = Some stream ->
    mem_inv psegsAUS m -> GlobShzA.glob_shz_tabA m ->
    stk psegsAUS m (ac_lo F) (ac_sp F-160) -> stk_shz0 psegsAUS m (ac_sp F-160) (ARM_STACK_A-160) ->
    RtCellsA.rt_cellsA m -> CalleeI6a.rt_real_slots m ->
    exists mode past pos skip err ma id k (str slack : list byte),
    let p := nthN i (pws c) 0 in let r := gzerror_ret OOM EMPTY p mode err ma in
    In (HB id p k) (A_minvA.LBa F LA LBL) /\ 248 <= k /\ gz_blkA m p /\ gz_fpA RNG p /\
    gz_mode_ok mode = true /\ gztell_cells psegsAUS m p mode past pos skip /\ gzerror_cells psegsAUS m p mode err ma /\
    pos+skip <= GzBoundS.GZ_OFF_MAX /\ -2^63 < pos+skip /\
    0 < r < 2^64 /\ r+Z.of_nat (length str)+1+Z.of_nat (length slack) <= ac_lo F /\
    (r+Z.of_nat (length str)+1+Z.of_nat (length slack) <= SHB \/ HIGHMEM_LO <= r) /\
    (r+Z.of_nat (length str)+1+Z.of_nat (length slack) <= AddrAUS.img_hi \/ AddrAUS.img_hi <= r) /\
    A_serKeptA.ser_inblkA (A_minvA.LBa F LA LBL) r (Z.of_nat (length str)+1) /\
    bytes_at psegsAUS m r (str ++ Z_to_bv 8 0 :: slack) /\ A_serStrA.strlen_okA RNG m (ac_sp F-192) r str slack /\
    stream = DslState.ser_tag 71 ++ DslState.ser_u32 n ++ DslState.ser_i64 (gzeof_val p mode past) ++
        DslState.ser_i64 (gztell_val p mode past pos skip) ++ DslState.ser_i64 err ++
        DslState.ser_str (if r =? 0 then None else Some (map bv_unsigned str)).

  Proof using LR_SLOTX TAIL8.
    intros F K SPE RNG d state c i o n stream LA LBL f m CTX FP LR HA DI HI NTH SF MI GS ST SZ RT RS.
    assert (OG : exists g, o = ZO_gz g) by
      (destruct o; cbn [SAU_ser_callS.ser_gz_streamfSAU] in SF; try discriminate SF; eexists;reflexivity).
    destruct OG as [g ->]. injection SF as SE.
    assert (OBJ : h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g)) by (rewrite NTH;reflexivity).
    destruct ((proj1 (LR_SLOTX m d (pws c) LA LBL LR)) i g HI OBJ) as [GR _].
    set (p := nthN i (pws c) 0) in *. set (bm := LibBlkMapA.bmapA (d_blocks d) LBL) in *.
    assert (INC : forall b id a k, bm b = Some (id,a,k) -> In (HB id a k) (A_minvA.LBa F LA LBL)).
    { intros b id a k KEY. unfold A_minvA.LBa. apply in_or_app;left.
      change (In (to_ablock (id,a,k)) (map to_ablock (ac_lb F ++ LA ++ LBL))). apply in_map.
      apply in_or_app;right;apply in_or_app;right. eapply LibBlkMapA.bmapA_In;exact KEY. }
    pose proof GR as (pa & ma0 & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
      SELF & _ & _ & _ & _ & _ & RG & _ & _ & MODES & _ & BLK).
    destruct SELF as (((id & a) & k) & KEY & BASE & SIZE).
    change (a = p) in BASE. subst a. change (248 <= k) in SIZE.
    pose proof (INC _ _ _ _ KEY) as INB. assert (IX : In (HB id p k) (FB3 f :: A_minvA.LBa F LA LBL)) by (right;exact INB).
    pose proof (AI_block_bounds AI _ _ _ _ _ _ HA IX) as (IH & _).
    change (AddrAUS.img_hi <= p) in IH. assert (IP : 0 < AddrAUS.img_hi) by (vm_compute;easy).
    assert (P0 : 0 < p) by lia.
    assert (PF : gz_fpA RNG p).
    { destruct (GzCallInstSAU.gzc_aheap_fp_lawA AI _ _ _ _ _ (id,p,k) HA IX) as [RD SH].
      change (rng RNG p k) in RD. change (rng RNG (shadow_of p) (Z.of_nat (nshz p k))) in SH.
      split; eapply rng_sub; [exact RD|lia|lia|exact SH|lia|].
      rewrite !ShzArithA.nshz_val by lia.
      assert ((p+248-1)/8 <= (p+k-1)/8) by (apply Z.div_le_mono;lia). lia. }
    assert (VAL : GzqS.gz_valid g = true) by (unfold GzqS.gz_valid;destruct MODES as [-> | ->];reflexivity).
    pose proof (gzrep_gztell_cellsSAU _ _ m bm p g GR P0) as TC.
    destruct (gzrep_gzerror_cellsSAU _ _ m bm p g GR P0) as (ma & MSG & EC).
    pose proof (proj1 CTX) as (_ & LO & _).
    destruct (gz_msg_chars F RNG m state _ f bm p g ma FP LO MI GS HA INC MSG RG VAL P0) as (MR & str & sl & CH & EQ).
    specialize (EC MR).
    pose proof (gz_chars_strlen F K SPE RNG m _ _ str sl CTX FP MI ST SZ RT RS CH) as SOK.
    pose proof (GzBytesS.gz_ranges_posbound g RG) as ((SK0 & PH0) & PB).
    pose proof (proj1 RG) as HV. unfold gz_u32 in HV.
    pose proof (proj1 (proj2 RG)) as POS. unfold gz_s64 in POS.
    unfold GzStateS.GZ_OFF_MAX in PB.
    assert (PZ : (p =? 0) = false) by (apply Z.eqb_neq;lia).
    assert (EOF : gzeof_val p (gz_mode g) (gz_past g) = GzqS.gzeof_m g) by
      (unfold gzeof_val,GzqS.gzeof_m;rewrite PZ;reflexivity).
    assert (TELL : gztell_val p (gz_mode g) (gz_past g) (gz_pos g) (gz_skip g) = GzqS.gztell_m g).
    { unfold gztell_val,GzqS.gztell_m. rewrite PZ. change (gz_mode_ok (gz_mode g)) with (GzqS.gz_valid g).
      rewrite VAL. cbn [negb]. rewrite ser_gz_siteSU_proof.gz_s64_id; [reflexivity|].
      destruct (gz_past g =? 0);lia. }
    exists (gz_mode g), (gz_past g), (gz_pos g), (gz_skip g), (gz_err g), ma, id, k, str, sl.
    cbv zeta. fold p.
    split; [exact INB|]. split; [exact SIZE|]. split; [exact BLK|]. split; [exact PF|].
    split; [exact VAL|]. split; [exact TC|]. split; [exact EC|].
    split; [unfold GzBoundS.GZ_OFF_MAX;lia|]. split; [lia|].
    destruct CH as (RR & RL & RA & RI & RB & B & _).
    split; [exact RR|]. split; [exact RL|]. split; [exact RA|]. split; [exact RI|].
    split; [exact RB|]. split; [exact B|]. split; [exact SOK|].
    rewrite EOF,TELL,EQ. change (ZSerS.ser_gzS (d_t d) n g = stream) in SE.
    rewrite <- SE. unfold ZSerS.ser_gzS,GzqS.gz_errnum. rewrite VAL. reflexivity.
  Qed.
End Semantic.
