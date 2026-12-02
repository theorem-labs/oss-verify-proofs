(*         (ZD2_U, deflateSetDictionary,           ): the bridge into setdict's E1 body (D6U/SetDict6uD.sd_body) at
   + 0x1c8: the maps, ranges, apartness, image facts and alignments its Section asks (fw_pre's environment, LF off the
   image, ub_pre), from srep_at, the free stack and the statement's E1 premises. ZdDeflRepU.zrh6u_of_srep_at's proof,
   without the output buffer (setdict has none) and without .data.rel.ro (fill_window's ROM6u lies below it). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require HookU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel FillWinMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import ZSLayout DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Segs6u DS6u Callee6u FillWin6uA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require LibRepP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require ZdStmtDU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require ZdStmt2DU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdDeflRepU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).

Section Env.
Context {rc : runConstT}.

(** the E1 environment at the call of fill_window (+ 0x1ec at zlib 1.4). [spf] is the frame's sp; [inp] / [inb] the
    dictionary's tail. 272 = fill_window's stack need in zlib 1.4's UBSan image (D6U's fw_pre; 256 at 1.3.1) *)
Lemma sd_env : forall (m : mem) L HA pv z ds S p gh (inb : list Z) inp lo spf cap outp resv,
  ZdRepU.srep_at m L HA pv z ds S p gh ->
  stk psegs m lo spf -> lo + 528 <= spf -> ATOP <= lo ->
  ZdStmt2DU.stk_apart L pv ds lo (Z_to_bv 64 (spf + 80)) ->
  (pv + 112 <= AddrU.img_lo \/ AddrU.img_hi <= pv) ->
  0 < inp -> inp + zlength inb <= lo ->
  (forall a, inp - 1 <= a < inp + zlength inb -> ~ LibRepP.fp_strm pv a /\ ~ LibRepP.fp_blks L (LibInvD.def_blks ds) a) ->
  spf + 80 <= 2^63 -> pv + 112 <= 2^63 ->
  let X := set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z)) in
  let zp := zp_of inp outp resv in
  MemRel.mapped m (spf - 272) 272 /\ MemRel.mapped m S dsl_SIZE
  /\ MemRel.mapped m (p_window p) (2 * ds_w_size X) /\ MemRel.mapped m (p_prev p) (2 * ds_w_size X)
  /\ MemRel.mapped m (p_head p) (2 * ds_hash_size X) /\ MemRel.mapped m (p_strm p) zsl_SIZE
  /\ 272 <= spf <= 2^63
  /\ (0 <= S /\ S + dsl_SIZE <= 2^63)
  /\ (0 < p_window p /\ p_window p + 2 * ds_w_size X <= 2^63)
  /\ (0 <= p_prev p /\ p_prev p + 2 * ds_w_size X <= 2^63)
  /\ (0 <= p_head p /\ p_head p + 2 * ds_hash_size X <= 2^63)
  /\ (0 <= p_strm p /\ p_strm p + zsl_SIZE <= 2^63)
  /\ (0 <= zp_in zp /\ zp_in zp + arr_len (cs_input (ds_strm X)) < 2^63)
  /\ FillWinMem.apart_all (FillWinMem.fw_regions 272 S spf p zp X)
  /\ (forall x, MemRel.in_franges (FillWin6uA.LF S spf p X) x -> Callee6u.IMG6U_LO <= x < Callee6u.IMG6U_HI -> False)
  /\ (S + dsl_SIZE <= Callee6u.IMG6U_LO \/ Callee6u.IMG6U_HI <= S)
  /\ FillWin6uA.ub_pre S p zp /\ 2 <= p_head p /\ 2 <= p_prev p.
Proof.
  intros m L HA pv z ds S p gh inb inp lo spf cap outp resv SA ST SPL ATL SAP PVI I0 IL IAP SP47 PV47 X zp.
  pose proof ATOP_lo as AL.
  pose proof (zlength_nonneg inb) as LEN0.
  destruct SA as (ZS & PS & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & BA & BL & WR & AP & DI).
  clear SC AR TL WA PA HD BA BY RG GZ.
  destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & PV8 & _).
  destruct DZ as (WB & HB & EWS & EWM & EHS & EHM & EHSH & ELB & EWIN & LW & LP & LH & LB & EPBS).
  destruct DI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & P2 & H2 & SRg & S47 & WRg & W47 & PRg & P47 & HRg & H47 & _ & _ & _).
  destruct BL as (GS & (bw & EBW & GW) & (bp & EBP & GP) & (bh & EBH & GH) & (bb & EBB & GB) & _).
  destruct WR as (WRS & WRW & WRP & WRH & _ & WS). rewrite PS in WS. unfold ZdRepU.dsk_apart in AP.
  assert (WS9 : 512 <= ds_w_size ds) by (rewrite EWS; change 512 with (2 ^ 9); apply Z.pow_le_mono_r; lia).
  assert (HS8 : 256 <= ds_hash_size ds) by (rewrite EHS; change 256 with (2 ^ 8); apply Z.pow_le_mono_r; lia).
  rewrite LW in GW, WRW, W47, WRg, AP. rewrite LP in GP, WRP, P47, PRg, AP. rewrite LH in GH, WRH, H47, HRg, AP.
  unfold DS6u.ds6u_SIZE in GS, WRS, SRg, S47, AP.
  clear EWS EWM EHS EHM EHSH ELB EWIN LW LP LH LB EPBS WB HB.
  pose proof (def_blks_in ds bw bp bh bb EBW EBP EBH EBB) as EDB.
  unfold ZdStmt2DU.stk_apart, ZdStmt2DU.strm_ivls in SAP. rewrite EDB in SAP, IAP.
  rewrite (unsigned_lit (spf + 80)) in SAP by (clear - SP47 SPL ATL AL; lia).
  apply Forall_cons_iff in SAP as [SV SAPb]. cbn [fst snd] in SV. unfold ZdStmtDU.ZSTRM_SIZE in SV.
  rewrite Forall_forall in SAPb.
  set (ids := [ds_self_blk ds; bw; bp; bh; bb]) in *.
  (* the four heap regions: inside blocks of the stream (fp_blks), each at or above the entry sp or at or below lo *)
  destruct (grant_in_blk L ids (ds_self_blk ds) S 5968 (in_eq _ _) GS) as (lS & hS & IS & LS & HS & FS).
  destruct (grant_in_blk L ids bw (p_window p) (2 * ds_w_size ds) (in_cons _ _ _ (in_eq _ _)) GW)
    as (lW & hW & IW & LW' & HW' & FW).
  destruct (grant_in_blk L ids bp (p_prev p) (2 * ds_w_size ds) (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _))) GP)
    as (lP & hP & IP & LP' & HP' & FP).
  destruct (grant_in_blk L ids bh (p_head p) (2 * ds_hash_size ds) (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _)))) GH)
    as (lH & hH & IH & LH' & HH' & FH).
  pose proof (SAPb _ IS) as SS. pose proof (SAPb _ IW) as SW. pose proof (SAPb _ IP) as SP'. pose proof (SAPb _ IH) as SH'.
  cbn [fst snd] in SS, SW, SP', SH'.
  clear SAPb IS IW IP IH GS GW GP GH GB.
  (* plain ranges *)
  assert (RS : 0 < S /\ S + 5968 <= 2^47) by (clear - S0 S47; lia).
  assert (RW : 0 < p_window p /\ p_window p + 2 * ds_w_size ds <= 2^47) by (clear - WRg W47; lia).
  assert (RP : 0 < p_prev p /\ p_prev p + 2 * ds_w_size ds <= 2^47) by (clear - PRg P47; lia).
  assert (RH : 0 < p_head p /\ p_head p + 2 * ds_hash_size ds <= 2^47) by (clear - HRg H47; lia).
  assert (LOs : lo + 528 <= spf /\ 0x7fff7f800000 <= lo) by (clear - SPL ATL AL; lia).
  (* the image *)
  assert (OS : S + 5968 <= AddrU.img_lo \/ AddrU.img_hi <= S) by (clear - SRg; lia).
  assert (OW : p_window p + 2 * ds_w_size ds <= AddrU.img_lo \/ AddrU.img_hi <= p_window p) by (clear - WRg; lia).
  assert (OP : p_prev p + 2 * ds_w_size ds <= AddrU.img_lo \/ AddrU.img_hi <= p_prev p) by (clear - PRg; lia).
  assert (OH : p_head p + 2 * ds_hash_size ds <= AddrU.img_lo \/ AddrU.img_hi <= p_head p) by (clear - HRg; lia).
  (* the frame against everything *)
  assert (A0S : spf - 272 + 272 <=S \/ S + 5968 <= spf - 272) by (clear - SS LS HS LOs; lia).
  assert (A0W : spf - 272 + 272 <=p_window p \/ p_window p + 2 * ds_w_size ds <= spf - 272)
    by (clear - SW LW' HW' LOs; lia).
  assert (A0P : spf - 272 + 272 <=p_prev p \/ p_prev p + 2 * ds_w_size ds <= spf - 272)
    by (clear - SP' LP' HP' LOs; lia).
  assert (A0H : spf - 272 + 272 <=p_head p \/ p_head p + 2 * ds_hash_size ds <= spf - 272)
    by (clear - SH' LH' HH' LOs; lia).
  assert (A0V : spf - 272 + 272 <=pv \/ pv + 112 <= spf - 272) by (clear - SV LOs; lia).
  assert (A0I : spf - 272 + 272 <=inp \/ inp + zlength inb <= spf - 272) by (clear - IL LOs; lia).
  (* the heap regions and the stream against the dictionary (pointwise premises) *)
  assert (FV : forall a, pv <= a < pv + 112 -> LibRepP.fp_strm pv a) by (intros a Ha; unfold LibRepP.fp_strm; cbn; clear - Ha; lia).
  assert (AXI : forall Y n, 0 < n -> (forall a, Y <= a < Y + n -> LibRepP.fp_blks L ids a) -> FillWinMem.apart (Y, n) (inp, zlength inb)).
  { intros Y n Hn HY. apply apart_below; [exact Hn| exact LEN0|]. intros x Hx Hy.
    apply (proj2 (IAP x Hy)). exact (HY x Hx). }
  assert (NW : 0 < 2 * ds_w_size ds) by (clear - WS9; lia).
  assert (NH : 0 < 2 * ds_hash_size ds) by (clear - HS8; lia).
  assert (ASI := AXI S 5968 eq_refl FS). assert (AWI := AXI _ _ NW FW). assert (API := AXI _ _ NW FP).
  assert (AHI := AXI _ _ NH FH).
  assert (AVI : FillWinMem.apart (pv, 112) (inp, zlength inb)).
  { apply apart_below; [exact eq_refl| exact LEN0|]. intros x Hx Hy. apply (proj1 (IAP x Hy)). exact (FV x Hx). }
  clear AXI.
  (* the maps *)
  assert (MF : MemRel.mapped m (spf - 272) 272)
    by (apply (mapped_of_stk m lo spf); [exact ST| clear - LOs; lia| clear - LOs; lia| clear - LOs; lia]).
  assert (MS : MemRel.mapped m S 5968) by (exact (mapped_of_wr_at m S 5968 WRS OS)).
  assert (MW : MemRel.mapped m (p_window p) (2 * ds_w_size ds)) by (exact (mapped_of_wr_at m _ _ WRW OW)).
  assert (MP : MemRel.mapped m (p_prev p) (2 * ds_w_size ds)) by (exact (mapped_of_wr_at m _ _ WRP OP)).
  assert (MH : MemRel.mapped m (p_head p) (2 * ds_hash_size ds)) by (exact (mapped_of_wr_at m _ _ WRH OH)).
  assert (MV : MemRel.mapped m pv 112) by (exact (mapped_of_wr_at m pv 112 WS PVI)).
  clear WRS WRW WRP WRH WS.
  subst X zp.
  unfold dsl_SIZE, zsl_SIZE, zp_of.
  cbn [zp_in zp_out ds_w_size ds_hash_size set_strm set_gzhead cstrm_of_call cs_input zc_input ds_strm].
  rewrite arr_len_of_list. rewrite PS.
  split; [exact MF|]. split; [exact MS|]. split; [exact MW|]. split; [exact MP|]. split; [exact MH|].
  split; [exact MV|]. split; [clear - LOs SP47; lia|].
  split; [clear - RS; lia|]. split; [clear - RW; lia|]. split; [clear - RP; lia|]. split; [clear - RH; lia|].
  split; [clear - PV0 PV47; lia|]. split; [clear - I0 IL LOs SP47 LEN0; lia|].
  split.
  { unfold FillWinMem.fw_regions. cbn [zp_in ds_w_size ds_hash_size set_strm set_gzhead cs_input cstrm_of_call zc_input
                                       ds_strm dsl_SIZE zsl_SIZE].
    rewrite arr_len_of_list, PS. unfold dsl_SIZE, zsl_SIZE.
    cbn [ZdRepU.all_apart] in AP. destruct AP as (AV & AS & AW & AP' & AH & _).
    repeat match goal with H : Forall _ (_ :: _) |- _ => apply Forall_cons_iff in H; destruct H end.
    cbn [fst snd] in *.
    cbn [FillWinMem.apart_all FillWinMem.apart_from].
    repeat split; unfold FillWinMem.apart; cbn [fst snd]; first [assumption | apply or_comm; assumption | unfold FillWinMem.apart in *; cbn [fst snd] in *; assumption | unfold FillWinMem.apart in *; cbn [fst snd] in *; apply or_comm; assumption]. }
  split.
  { intros x Hx Hi. unfold Callee6u.IMG6U_LO, Callee6u.IMG6U_HI in Hi.
    unfold FillWin6uA.LF in Hx. cbn [ds_w_size ds_hash_size set_strm set_gzhead] in Hx. rewrite PS in Hx.
    cbn [MemRel.in_franges] in Hx.
    destruct Hx as [Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[]]]]]]]]]]]];
      [ clear - Hx Hi LOs | clear - Hx Hi OS | clear - Hx Hi OS | clear - Hx Hi OS | clear - Hx Hi OS | clear - Hx Hi OS
      | clear - Hx Hi OW | clear - Hx Hi OP | clear - Hx Hi OH | clear - Hx Hi PVI | clear - Hx Hi PVI ]; lia. }
  split; [unfold Callee6u.IMG6U_LO, Callee6u.IMG6U_HI; clear - OS; lia|].
  split.
  { constructor; cbn [zp_in]; rewrite ?PS; try assumption; try (clear - I0; lia). }
  split.
  - clear - RH H2. apply Z.mod_divide in H2; [|lia]. destruct H2 as [k Hk]. lia.
  - clear - RP P2. apply Z.mod_divide in P2; [|lia]. destruct P2 as [k Hk]. lia.
Qed.


Lemma in_or_app_fr_inv : forall (F G : MemRel.franges) x,
  MemRel.in_franges (F ++ G) x -> MemRel.in_franges F x \/ MemRel.in_franges G x.
Proof.
  induction F as [|[lo len] F IH]; intros G x H; cbn [app MemRel.in_franges] in *; [right; exact H|].
  destruct H as [H|H]; [left; left; exact H|]. destruct (IH G x H) as [A|A]; [left; right; exact A | right; exact A].
Qed.

(** the post side: the E1 body's write set (FillWin6uA.LF plus SetDict6uD.FST) lies off the image, inside the stream's
    intervals and the free stack, and apart from the struct's tree arrays and the pending buffer (which it keeps) *)
Lemma sd_env2 : forall (m : mem) L HA pv z ds S p gh lo spf X,
  ZdRepU.srep_at m L HA pv z ds S p gh ->
  lo + 528 <= spf -> ATOP <= lo -> ZdStmt2DU.stk_apart L pv ds lo (Z_to_bv 64 (spf + 80)) ->
  (pv + 112 <= AddrU.img_lo \/ AddrU.img_hi <= pv) -> spf + 80 <= 2^63 ->
  ds_w_size X = ds_w_size ds -> ds_hash_size X = ds_hash_size ds ->
  let F := FillWin6uA.LF S spf p X ++ [(S + 48, 4); (S + 160, 12); (S + 184, 4)] in
  (forall x, MemRel.in_franges F x -> x < AddrU.img_lo \/ AddrU.img_hi <= x)
  /\ (forall x, outside (ZdStmt2DU.strm_ivls L pv ds ++ [(lo, spf)]) x -> ~ MemRel.in_franges F x)
  /\ MemRel.disj_franges F (S + 212) 5669
  /\ MemRel.disj_franges F (p_pending_buf p) (arr_len (ds_pending_buf ds)).
Proof.
  intros m L HA pv z ds S p gh lo spf X SA SPL ATL SAP PVI SP47 EWX EHX F.
  pose proof ATOP_lo as AL.
  pose proof SA as SA0.
  destruct SA as (ZS & PS & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & BA & BL & WR & AP & DI).
  clear SC AR TL WA PA HD BA BY RG GZ WR.
  destruct DZ as (WB & HB & EWS & EWM & EHS & EHM & EHSH & ELB & EWIN & LW & LP & LH & LB & EPBS).
  destruct DI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & P2 & H2 & SRg & S47 & WRg & W47 & PRg & P47 & HRg & H47 & BRg & B47 & _).
  destruct BL as (GS & (bw & EBW & GW) & (bp & EBP & GP) & (bh & EBH & GH) & (bb & EBB & GB) & _).
  unfold ZdRepU.dsk_apart in AP.
  rewrite LW in GW, W47, WRg, AP. rewrite LP in GP, P47, PRg, AP. rewrite LH in GH, H47, HRg, AP.
  unfold DS6u.ds6u_SIZE in GS, SRg, S47, AP.
  pose proof (def_blks_in ds bw bp bh bb EBW EBP EBH EBB) as EDB.
  unfold ZdStmt2DU.stk_apart, ZdStmt2DU.strm_ivls in SAP. rewrite EDB in SAP.
  rewrite (unsigned_lit (spf + 80)) in SAP by (clear - SP47 SPL ATL AL; lia).
  apply Forall_cons_iff in SAP as [SV SAPb]. cbn [fst snd] in SV. unfold ZdStmtDU.ZSTRM_SIZE in SV.
  rewrite Forall_forall in SAPb.
  set (ids := [ds_self_blk ds; bw; bp; bh; bb]) in *.
  destruct (grant_in_blk L ids (ds_self_blk ds) S 5968 (in_eq _ _) GS) as (lS & hS & IS & LS & HS & FS).
  destruct (grant_in_blk L ids bw (p_window p) (2 * ds_w_size ds) (in_cons _ _ _ (in_eq _ _)) GW)
    as (lW & hW & IW & LW' & HW' & FW).
  destruct (grant_in_blk L ids bp (p_prev p) (2 * ds_w_size ds) (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _))) GP)
    as (lP & hP & IP & LP' & HP' & FP).
  destruct (grant_in_blk L ids bh (p_head p) (2 * ds_hash_size ds) (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _)))) GH)
    as (lH & hH & IH & LH' & HH' & FH).
  destruct (grant_in_blk L ids bb (p_pending_buf p) (arr_len (ds_pending_buf ds)) (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _))))) GB)
    as (lB & hB & IB & LB' & HB' & FB).
  pose proof (SAPb _ IS) as SS. pose proof (SAPb _ IW) as SW. pose proof (SAPb _ IP) as SP'. pose proof (SAPb _ IH) as SH'.
  pose proof (SAPb _ IB) as SB'. cbn [fst snd] in SS, SW, SP', SH', SB'.
  clear SAPb.
  assert (LOs : lo + 528 <= spf /\ 0x7fff7f800000 <= lo) by (clear - SPL ATL AL; lia).
  cbn [ZdRepU.all_apart] in AP. destruct AP as (AV & AS & AW & AP' & AH & _).
  apply Forall_cons_iff in AV as [AVS AV]. apply Forall_cons_iff in AV as [AVW AV].
  apply Forall_cons_iff in AV as [AVP AV]. apply Forall_cons_iff in AV as [AVH AV].
  apply Forall_cons_iff in AV as [AVB _].
  apply Forall_cons_iff in AS as [ASW AS]. apply Forall_cons_iff in AS as [ASP AS].
  apply Forall_cons_iff in AS as [ASH AS]. apply Forall_cons_iff in AS as [ASB _].
  apply Forall_cons_iff in AW as [AWP AW]. apply Forall_cons_iff in AW as [AWH AW].
  apply Forall_cons_iff in AW as [AWB _].
  apply Forall_cons_iff in AP' as [APH AP']. apply Forall_cons_iff in AP' as [APB _].
  apply Forall_cons_iff in AH as [AHB _].
  cbn [fst snd] in AVS, AVW, AVP, AVH, AVB, ASW, ASP, ASH, ASB, AWP, AWH, AWB, APH, APB, AHB.
  assert (LB0 : 0 <= arr_len (ds_pending_buf ds)) by (rewrite LB; clear - ELB; pose proof (Z.pow_nonneg 2 (ds_hash_bits ds - 1)); lia).
  subst F. unfold FillWin6uA.LF. rewrite EWX, EHX, PS.
  split; [| split; [| split]].
  - intros x Hx. apply in_or_app_fr_inv in Hx. cbn [MemRel.in_franges] in Hx.
    destruct Hx as [Hx|Hx];
      [ destruct Hx as [Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[]]]]]]]]]]]]
      | destruct Hx as [Hx|[Hx|[Hx|[]]]] ];
      first [ clear - Hx LOs; lia | clear - Hx SRg; lia | clear - Hx WRg; lia | clear - Hx PRg; lia
            | clear - Hx HRg; lia | clear - Hx PVI; lia ].
  - intros x Hx Hin. apply outside_app_inv in Hx as [Hx1 Hx2]. cbn [outside] in Hx1, Hx2.
    destruct Hx1 as [HV HBk]. destruct Hx2 as [HL _]. unfold ZdStmtDU.ZSTRM_SIZE in HV.
    pose proof (outside_fp_blks _ _ _ HBk) as NB.
    apply in_or_app_fr_inv in Hin. cbn [MemRel.in_franges] in Hin.
    destruct Hin as [Hin|Hin];
      [ destruct Hin as [H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[]]]]]]]]]]]]
      | destruct Hin as [H|[H|[H|[]]]] ].
    + apply HL. clear - H LOs. lia.
    + apply NB. apply (srep_at_fp m L HA pv z ds S p gh _ SA0). left. clear - H. lia.
    + apply NB. apply (srep_at_fp m L HA pv z ds S p gh _ SA0). left. clear - H. lia.
    + apply NB. apply (srep_at_fp m L HA pv z ds S p gh _ SA0). left. clear - H. lia.
    + apply NB. apply (srep_at_fp m L HA pv z ds S p gh _ SA0). left. clear - H. lia.
    + apply NB. apply (srep_at_fp m L HA pv z ds S p gh _ SA0). left. clear - H. lia.
    + apply NB. apply (srep_at_fp m L HA pv z ds S p gh _ SA0). right; left. exact H.
    + apply NB. apply (srep_at_fp m L HA pv z ds S p gh _ SA0). right; right; left. exact H.
    + apply NB. apply (srep_at_fp m L HA pv z ds S p gh _ SA0). right; right; right; left. exact H.
    + apply HV. clear - H. lia.
    + apply HV. clear - H. lia.
    + apply NB. apply (srep_at_fp m L HA pv z ds S p gh _ SA0). left. clear - H. lia.
    + apply NB. apply (srep_at_fp m L HA pv z ds S p gh _ SA0). left. clear - H. lia.
    + apply NB. apply (srep_at_fp m L HA pv z ds S p gh _ SA0). left. clear - H. lia.
  - intros x Hx Hin. apply in_or_app_fr_inv in Hin. cbn [MemRel.in_franges] in Hin.
    destruct Hin as [Hin|Hin];
      [ destruct Hin as [H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[]]]]]]]]]]]]
      | destruct Hin as [H|[H|[H|[]]]] ];
      first [ clear - H Hx; lia | clear - H Hx SS LS HS LOs; lia
            | clear - H Hx ASW; lia | clear - H Hx ASP; lia | clear - H Hx ASH; lia | clear - H Hx AVS; lia ].
  - intros x Hx Hin. apply in_or_app_fr_inv in Hin. cbn [MemRel.in_franges] in Hin.
    destruct Hin as [Hin|Hin];
      [ destruct Hin as [H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[]]]]]]]]]]]]
      | destruct Hin as [H|[H|[H|[]]]] ];
      first [ clear - H Hx SB' LB' HB' LOs LB0; lia | clear - H Hx ASB LB0; lia | clear - H Hx AWB LB0; lia
            | clear - H Hx APB LB0; lia | clear - H Hx AHB LB0; lia | clear - H Hx AVB LB0; lia ].
Qed.

End Env.
