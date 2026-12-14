(* zlib 1.4 (      ,           ): the loop is compress2_z's now (compress2 is a 32-byte wrapper over it). Its control
   flow is the 1.3.1 loop's, 0x20 further from the entry (compress2_z + 0xa4 .. + 0x114), with other saved registers:
   s0 = destLen's cell, s1 = dest (1.3.1: sourceLen), s2 = sourceLen (1.3.1: the cap), s3 = left (1.3.1: source),
   s4 = the cap 2^32 - 1 (1.3.1: left). The walk statements (c2_K, c2_site1 / 2, c2_rin, c2_rout, c2_pass, c2_X,
   c2_loop, c2_loop0) name these registers and offsets; the two return pcs are crc32_z+0x510 and crc32_z+0x558. The comments
   below still give the 1.3.1 offsets. *)
(** * DU/Zc/ZcC2LoopU: compress2's deflate loop on U (unit-d, ZC_U). The machine loop

      do { if (avail_out == 0) refill out; if (avail_in == 0) refill in; err = deflate(&stream, len ? 0 : 4); }
      while (err == Z_OK);

    (compress2+0xa4 .. +0xf4 on the UBSan image, the stream at compress2's sp) against the model's [compress2_loop]:
    one pass per [compress2_body], from the deflate contract over the zc stream ([ZdStmt2DU.deflate_stmtU] at
    [srep_def_h HK_ZC] and the trivial trep,             's        /        rulings), the passes bounded by the measure
    [c2M] under [C2_PROG] (each Z_OK pass consumes or produces: a Section hypothesis, discharged by the model's
    progress lemma).
    This part: what a deflate call keeps (the client addresses outside the output, by the call's munch), and one pass's
    deflate call ([c2_call]). *)
(*           decmapU: added for the decimal-address relabel *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require RDriver_iface.   (* PRELRO_LO / PRELRO_HI: the      re-point of U_RELRO_LO / U_RELRO_HI *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import SymAddrR2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate InflateHead.
Import -(notations) ZIface DeflateState InflateState Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.   (* the build's address table: qualified names only, never Import *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require ZRepU.   (* hook_kind, HK_ZC, gzh_addr: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRepU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqU.   (* srep_def_h: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateDeq.   (* dcoreq: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require ZcStmtDU.   (* zcX: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zc Require ZcModel.   (* deflate_gm_null: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc Require ZcRep0U.   (* srep_def_zc0, DEF's stream (C1 rider): qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Malloc_ifaceP.   (* rw_cells_app: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdLawsU ZdLawsHkU.   (* zs_cur, cur_ivl, curf_hk: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZLogCompress ZArmsFacts12.   (* CI, c2_body_CI, bytesZ: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateInv DeflInvCore RefDeflateRel RefDeflatePost.   (* DI, dcore_entry: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsD.   (* dslp_window_bad: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zc Require ZcProgU.   (* core_prog: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateDeqCore.   (* HWL: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zc Require ZcHwlU.   (* HWL_pres_deflate_m: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateHdrpDef DeflInitLib.   (* E7.0f: HDRP, sLM: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (* addr! *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.   (* br_t / br_f *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZdStmtDU ZdStmt2DU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*               speed: flia below *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZcC2LoopU () := KReplay.lz_vm "##suI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00!sH<4list00C99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees3Lib5Frame3ivlI!sm[7DslSpec6DState6dstate!tf^6Malloc8ProgDeps4bptrI8!tm^Zlib2zt00!sld4zobj!uR^!vK'5VmRep9aef_cellsC:!swZ4D17b2DU5DUImg5pseg!ssk:PAEF_BLOCK!sxj8!sx$EXT!{:25Logic3and!{5b4Step8rw!vs%K!|HA2I!|H`Cells4cell00K!spk4C!#4I?7Z_to_bv!#4L=Z!#4#-!un81C56Stdlib6ZArith6BinInt1Z3add!uAl2C!#3Xi9d_sched3!sxoalloc_n!udl1!tj\4!tg$Prelim7zlength!|~\6Common3Dsl8DslBytes4byte!sxk!v^%!wV$_ext!wXk5d_cfg!~u82ex!#;K3!s@'q!#;e=3nat00C!#<N;!w0&!sF13Nat3subK!s|@2!sEA1!yll5!u5<3app!sC,5Lists7ListDef3mapI!#3$>!#>rf5munch!sogwmonoC;!#9Xa2Zc9ZcC2LoopU4woutK!#9[;1!#ByF1C<!tao8Img!uf$B!#:=&_img_frameI4!#77%9micromega:ZM!s1';!#7L$!tP$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#F7<uni!t\?4ki!wk%!tXK!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_soundK!#53:1!va=bool!#Kl-!sF81!tZA=!tZ0C!yQ<4fi!ts/!#3W5!#?9<2le!wcE3!se<6of_natC!#6Od:!}&%size!w6:x01I!#;lZ8ZlibSpec6zmodel7Deflate4c2st00!#3Qp2C27c2_bookC!u#s9c2_in_pos!t%t;c2_avail_in!t't<c2_sourceLe!t+y!u1%out!t+t7c2_left!#;Jp6c2_out!#Ap8or!#Ap-!#>}06Forall00!~3>!tzr5c2_ai!szvo!#LZ<sub!t?ulf!szusl!szufl!{+l6ZIface8Z_FINISH!w834Znat5Nat2Z9is_nonneg!w]<>pow_po!sND3pow!{A84True!zz>:pow!t''!#:749SatDivModCZ_mod!sP&!t\C6modul!z'=7div_modC!#Ei7not!u^=mul!sC=div!sC<=mod!vh$bound!sMAneg!sM25!v,$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#@K;:comparison!wo>7!sL%e!#Fo?2!#FQE8!#?gD!#O7<!#e]&2!wK=eqb!sC=ltb!#8~s6C2_MAX!zL=eqb_eq!sF=ltb_ltK!#DK?!#K</2!#GdC5Psatz06!sOK!sxL4!x+>3Pol!#O3>1Z03!u\N1!z%@3!#J`H5!sMI1!zwF6!zwE7!smF3!#JDA!|RG5!tYE4!~$=eqb_neq!#5T79False_ind!tUF7!#8A75!si$!#[23!sC%8eq_ind_r!#YA;4negb!#;Ur:Z_NO_FLUSH".
Local Ltac flia := first [ solve [ LiaFastL.alia ] | lia ].   (* pruned-context lia first, the plain lia as fallback *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** [outside] from a pointwise fact on every window *)
Lemma outside_of_forall : forall W x, Forall (fun iv : Z * Z => ~ (fst iv <= x < snd iv)) W -> outside W x.
Proof.
  induction W as [|[l h] W IH]; intros x H; cbn [outside]; [exact I|].
  inversion H as [|? ? H1 H2]; subst. split; [exact H1| exact (IH x H2)].
Qed.

Lemma Forall_blk_ivls : forall (P : Z * Z -> Prop) (L : N -> option block) (ids : list N),
  (forall b blk, In b ids -> L b = Some blk -> P (blk_addr blk, blk_addr blk + blk_size blk)) -> Forall P (blk_ivls L ids).
Proof.
  intros P L ids H. unfold blk_ivls. apply Forall_forall. intros iv Hiv.
  apply in_flat_map in Hiv. destruct Hiv as (b & Hb & Hiv).
  destruct (L b) as [blk|] eqn:E; [| destruct Hiv].
  destruct Hiv as [<-|[]]. exact (H b blk Hb E).
Qed.

Lemma nodup_map_eq : forall {A B} (f : A -> B) (l : list A) x y,
  List.NoDup (map f l) -> In x l -> In y l -> f x = f y -> x = y.
Proof.
  intros A B f l. induction l as [|a l IH]; intros x y ND Hx Hy E; [destruct Hx|].
  cbn in ND. inversion ND as [|? ? NI ND']; subst.
  destruct Hx as [<-|Hx]; destruct Hy as [<-|Hy]; try reflexivity.
  - exfalso. apply NI. rewrite E. apply in_map. exact Hy.
  - exfalso. apply NI. rewrite <- E. apply in_map. exact Hx.
  - exact (IH x y ND' Hx Hy E).
Qed.

Section Keep.
  Context {rc : runConstT}.

  (** ** What a deflate call on a stream at [SP] (below the caller's [sp0]) keeps: every client address of the caller's
      block list [LB] outside [X] (which covers the output). The stream's blocks are heap blocks of the full list
      [LBx] that are not the caller's. *)
  Lemma rpres_of_strm_munch : forall (st : PState) (LB LBx : list block) (L : N -> option block) (ids : list N) (m m' : mem)
      (lo SP sp0 outp cap : Z) (X : Z -> Prop),
    RHEAP st LBx m -> (forall blk, In blk LB -> In blk LBx) ->
    (forall b blk, In b ids -> L b = Some blk -> In blk LBx /\ ~ In blk LB) ->
    SP + 112 <= sp0 -> ATOP <= lo -> lo <= SP ->
    (forall a, outp <= a < outp + cap -> X a) ->
    munch ((SP, SP + ZSTRM_SIZE) :: blk_ivls L ids ++ [(outp, outp + cap)] ++ [(lo, SP)]) m m' -> wmono psegs m m' ->
    rpres LB sp0 X m m'.
  Proof.
    intros st LB LBx L ids m m' lo SP sp0 outp cap X HP SUB BLK SPS ATL LOSP OX MU WM.
    pose proof (@ATOP_lo rc) as AL.
    assert (IMG : AddrU.img_hi < ATOP) by lia.
    intros a Ha HC HX. split; [| intros W0; apply WM; exact W0].
    apply MU. rewrite wa_unsigned by lia. apply outside_of_forall.
    assert (WHERE : sp0 <= a \/ (AddrU.seg2_lo <= a < AddrU.img_hi)
                    \/ (exists b, In b LB /\ blk_addr b <= a < blk_addr b + blk_size b)).
    { destruct HC as [H1|[[H1 _]|(b & Hb & Hr)]]; [left; lia| right; left; lia| right; right; exists b; split; [exact Hb| exact Hr]]. }
    (* every block of LB lies below ATOP *)
    assert (LBlo : forall b, In b LB -> blk_addr b + blk_size b <= ATOP).
    { intros b Hb. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HP (SUB b Hb)) as (_ & _ & _ & R & _). exact R. }
    constructor; [| apply Forall_app; split; [| apply Forall_app; split]].
    - (* the stream struct, in the caller's frame below sp0 and above lo *)
      cbn [fst snd]. unfold ZSTRM_SIZE. intros Hin.
      destruct WHERE as [W1|[W1|(b & Hb & Hr)]]; [lia| lia| pose proof (LBlo b Hb); lia].
    - (* the stream's blocks: heap blocks that are not the caller's *)
      apply Forall_blk_ivls. intros b blk Hb Hblk. cbn [fst snd]. intros Hin.
      destruct (BLK b blk Hb Hblk) as [INX NIN].
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blk HP INX) as (_ & _ & _ & R1 & R2).
      destruct WHERE as [W1|[W1|(b' & Hb' & Hr)]]; [lia| lia|].
      assert (NE : blk_id b' <> blk_id blk).
      { intros E. apply NIN. rewrite <- (nodup_map_eq blk_id LBx b' blk (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) (SUB b' Hb') INX E).
        exact Hb'. }
      pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP (SUB b' Hb') INX NE). lia.
    - (* the output, inside X *)
      constructor; [| constructor]. cbn [fst snd]. intros Hin. exact (HX (OX a Hin)).
    - (* the free stack [lo, SP) *)
      constructor; [| constructor]. cbn [fst snd]. intros Hin.
      destruct WHERE as [W1|[W1|(b & Hb & Hr)]]; [lia| lia| pose proof (LBlo b Hb); lia].
  Qed.
End Keep.

(** ** The model's pass, spelled out: the refills, the call, the update *)
Definition c2_out (x : c2st) : list Z := List.rev_append (c2_out_rev x) [].
Definition c2_ao (x : c2st) : Z :=
  if c2_avail_out x =? 0 then (if C2_MAX <? c2_left x then C2_MAX else c2_left x) else c2_avail_out x.
Definition c2_lf (x : c2st) : Z := if c2_avail_out x =? 0 then c2_left x - c2_ao x else c2_left x.
Definition c2_ai (x : c2st) : Z :=
  if c2_avail_in x =? 0 then (if C2_MAX <? c2_sourceLen x then C2_MAX else c2_sourceLen x) else c2_avail_in x.
Definition c2_sl (x : c2st) : Z := if c2_avail_in x =? 0 then c2_sourceLen x - c2_ai x else c2_sourceLen x.
Definition c2_fl (x : c2st) : Z := if negb (c2_sl x =? 0) then Z_NO_FLUSH else Z_FINISH.
Definition c2_zc (source : list Z) (x : c2st) : ZCall :=
  mkZCall (zfirstn (c2_ai x) (zskipn (c2_in_pos x) source)) (c2_ao x) (c2_z x).

Lemma c2_body_eq : forall source x,
  compress2_body source x =
    let '(s, r) := deflate_m (c2_s x) (c2_zc source x) (c2_fl x) in
    mkC2 s (zr_strm r) (c2_lf x) (c2_sl x) (c2_in_pos x + zr_consumed r) (c2_ai x - zr_consumed r)
         (c2_ao x - zlength (zr_output r)) (List.rev_append (zr_output r) (c2_out_rev x)) (zr_rc r).
Proof.
  intros source x. unfold compress2_body, c2_zc, c2_fl, c2_sl, c2_ai, c2_lf, c2_ao.
  destruct (c2_avail_out x =? 0); destruct (c2_avail_in x =? 0); reflexivity.
Qed.

(** the measure: input not yet consumed plus output room not yet used *)
Definition c2M (x : c2st) : Z := c2_avail_in x + c2_sourceLen x + c2_avail_out x + c2_left x.

(** the refills move bytes between the cursor and the rest, keeping the sums *)
Lemma c2_refill_sums : forall x, c2_ai x + c2_sl x = c2_avail_in x + c2_sourceLen x /\ c2_ao x + c2_lf x = c2_avail_out x + c2_left x.
Proof.
  intros x. unfold c2_sl, c2_lf. unfold c2_ai, c2_ao.
  destruct (Z.eqb_spec (c2_avail_in x) 0); destruct (Z.eqb_spec (c2_avail_out x) 0); cbv beta iota; split; lia.
Qed.

(** ** Progress (C2_PROG): under ZLogCompress's loop invariant, a Z_FINISH pass that returns Z_OK consumed input or
    produced output (ZcProgU.core_prog over the call's dcore entry state), so the measure drops *)
Lemma c2_body_prog : forall source B DL x, ZArmsFacts12.bytesZ source -> ZLogCompress.CI B DL x -> c2_sl x = 0 ->
  c2_err (compress2_body source x) = Z_OK -> c2M (compress2_body source x) < c2M x.
Proof.
  intros source B DL x Hsrc C SL0 EOK.
  destruct C as [Hdwf HDI Hlbs Had Hz Hleft Hao Hai Hsl Hpos Hout Hblks Hlen0 Htot Hrc0].
  pose proof (c2_refill_sums x) as (RS1 & RS2).
  assert (AO : 0 <= c2_ao x < 2^32).
  { unfold c2_ao, C2_MAX. destruct (Z.eqb_spec (c2_avail_out x) 0); [destruct (Z.ltb_spec 4294967295 (c2_left x)) |]; lia. }
  assert (AI : 0 <= c2_ai x < 2^32).
  { unfold c2_ai, C2_MAX. destruct (Z.eqb_spec (c2_avail_in x) 0); [destruct (Z.ltb_spec 4294967295 (c2_sourceLen x)) |]; lia. }
  assert (FL : c2_fl x = Z_FINISH) by (unfold c2_fl; rewrite SL0; reflexivity).
  rewrite c2_body_eq in EOK |- *. rewrite FL in EOK |- *. unfold deflate_m in EOK |- *.
  set (zc := c2_zc source x) in *.
  assert (Hzc : RefDeflateRel.zcall_ok zc).
  { subst zc. unfold RefDeflateRel.zcall_ok, c2_zc. cbn [zc_strm zc_avail_out zc_input]. split; [exact Hz|]. split; [exact AO|].
    split; [pose proof (ZLogCompress.zlength_zfirstn_le (c2_ai x) (zskipn (c2_in_pos x) source) ltac:(lia)); lia|].
    apply ZLogCompress.bytes_zfirstn_zskipn. exact Hsrc. }
  pose proof (DeflInvCore.dcore_entry (ds_w_size (c2_s x)) (ds_hash_size (c2_s x)) (ds_lit_bufsize (c2_s x) * 4)
                (zlength (zc_input zc)) (zc_avail_out zc) (zs_total_out (zc_strm zc)) (c2_s x) zc HDI Hzc Had
                eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) as D.
  pose proof (ZcProgU.core_prog_sum _ _ _ _ _ _ Hlbs _ D) as PG.
  destruct (deflate_core (set_strm (c2_s x) (cstrm_of_call zc)) Z_FINISH) as [s1 rc] eqn:EC.
  cbn [fst snd] in PG. cbn beta iota in EOK |- *. cbn [c2_err zr_rc zret_of_cs] in EOK.
  assert (LO : zlength (cs_output (ds_strm s1)) = zlength (cs_out_rev (ds_strm s1))) by exact (RefDeflatePost.zlength_cs_output _).
  destruct (PG EOK) as (P1 & P2 & P3). unfold c2M. cbn [c2_avail_in c2_sourceLen c2_avail_out c2_left zr_consumed zr_output zret_of_cs].
  rewrite LO. clear -P1 P2 P3 RS1 RS2. unfold ZIface.zlength in P2, P3. unfold zlength. lia.
Qed.

(** ** The window the patch-14 guard tests (E7.0's deflate_stmtU premise): DeflateInv's di_bs0 / di_ma1 cover two of
    its three cases, [hw_ok] the third (high_water covers strstart + lookahead at levels 1-9;                             ),
    which the loop takes from DeflateDeqCore's [HWL] (ZcHwlU) *)
Definition hw_ok (s : deflate_state) : Prop := ds_level s <> 0 -> ds_strstart s + ds_lookahead s <= ds_high_water s.

Lemma hw_ok_of_HWL : forall s, DeflateDeqCore.HWL s -> hw_ok s.
Proof. intros s H. exact (ZcHwlU.HWL_hw s H). Qed.

Lemma window_good : forall s, DeflateInv.DI s -> hw_ok s -> ZArmsD.dslp_window_bad s = false.
Proof.
  intros s [_ I] HW. unfold ZArmsD.dslp_window_bad.
  assert (EZ : ds_level (DeflateInv.zin s) = ds_level s /\ ds_block_start (DeflateInv.zin s) = ds_block_start s
               /\ ds_match_available (DeflateInv.zin s) = ds_match_available s /\ ds_strstart (DeflateInv.zin s) = ds_strstart s)
    by (destruct s; repeat split).
  destruct EZ as (E1 & E2 & E3 & E4).
  pose proof (DeflateInv.di_bs0 _ _ _ _ I) as BS0. pose proof (DeflateInv.di_ma _ _ _ _ I) as MA.
  pose proof (DeflateInv.di_ma1 _ _ _ _ I) as MA1.
  rewrite E1, E2 in BS0. rewrite E3 in MA, MA1. rewrite E1, E4 in MA1.
  destruct (Z.eqb_spec (ds_level s) 0) as [L0|L0].
  - apply Z.ltb_ge. exact (BS0 L0).
  - apply Bool.orb_false_iff. split; [apply Z.ltb_ge; exact (HW L0)|].
    destruct MA as [M|M]; rewrite M.
    + replace (negb (0 =? 0)) with false by reflexivity. rewrite Bool.andb_false_r. reflexivity.
    + replace (ds_strstart s =? 0) with false by (symmetry; apply Z.eqb_neq; specialize (MA1 M L0); lia).
      rewrite Bool.andb_false_r. reflexivity.
Qed.

(** ** E7.0f: deflateInit2_'s state (DeflInitLib.sLM: status INIT, or GZIP with wrap 2) has its header progress against
    any record *)
Lemma hdrp_LM : forall gzh g0 gw gp gh gb b0 bw bp bh bb cs wrp wb9 meml lv strat method,
  DeflateHdrpDef.HDRP gzh (DeflInitLib.sLM g0 gw gp gh gb b0 bw bp bh bb cs wrp wb9 meml lv strat method).
Proof.
  intros gzh g0 gw gp gh gb b0 bw bp bh bb cs wrp wb9 meml lv strat method.
  pose proof (DeflInitLib.sizes_LM g0 gw gp gh gb b0 bw bp bh bb cs wrp wb9 meml lv strat method)
    as (_ & _ & _ & _ & _ & _ & _ & _ & EW & ES & _).
  destruct (Z.eqb_spec wrp 2) as [W|W].
  - apply DeflateHdrpDef.HDRP_gzip; [| rewrite EW; exact W].
    rewrite ES. unfold DeflInitLib.rk_status'. destruct (Z.eqb_spec wrp 2); [reflexivity| contradiction].
  - apply DeflateHdrpDef.HDRP_init. rewrite ES. unfold DeflInitLib.rk_status'.
    destruct (Z.eqb_spec wrp 2); [contradiction| reflexivity].
Qed.

(** ** A zc stream represented with the empty header map has no gz header: gzhead 0 and a status outside the four
    header states (srep's twin agrees with the model state on both: DEQs' dcoreq; dsk_legal) *)
Lemma srep_zc_nohdr : forall (m : mem) (L : N -> option block) pv z ds gzh,
  ZdRepU.srep_def_h ZRepU.HK_ZC m L (fun _ => None) pv z ds -> DeflateHdrpDef.HDRP gzh ds ->
  ds_gzhead ds = 0 /\ ds_status ds <> EXTRA_STATE /\ ds_status ds <> NAME_STATE /\ ds_status ds <> COMMENT_STATE
  /\ ds_status ds <> HCRC_STATE.
Proof.
  (* r16 (            ): dsk_legal no longer excludes the header states (di_live dropped); HDRP does at gzhead 0 *)
  intros m L pv z ds gzh H HD.
  destruct H as (ds' & DQ & (S & p & gh & AT) & _ & LG & _).
  destruct AT as (_ & _ & _ & _ & _ & GZ & _).
  destruct DQ as (DR & _).
  destruct DR as (EQ & _).
  assert (EG : ds_gzhead ds' = ds_gzhead ds) by (unfold DeflateDeq.dcoreq in EQ; injection EQ; intros; assumption).
  unfold ZRepU.gzh_addr in GZ. destruct (ds_gzhead ds' =? 0) eqn:G0.
  - apply Z.eqb_eq in G0. assert (G : ds_gzhead ds = 0) by lia. split; [exact G|].
    destruct HD as (_ & HR & _).
    split; [intros E; exact (HR (or_introl E) G)|].
    split; [intros E; exact (HR (or_intror (or_introl E)) G)|].
    split; [intros E; exact (HR (or_intror (or_intror (or_introl E))) G) | intros E; exact (HR (or_intror (or_intror (or_intror E))) G)].
  - destruct GZ as (_ & GZ & _). discriminate GZ.
Qed.

Lemma rclient_range_sub : forall LB SP A n k n', rclient_range LB SP A n -> 0 <= k -> 0 <= n' -> k + n' <= n ->
  rclient_range LB SP (A + k) n'.
Proof.
  intros LB SP A n k n' H K0 N0 KN. destruct H as [H|[H|(b & Hb & H1 & H2)]].
  - left. lia.
  - right; left. lia.
  - right; right. exists b. split; [exact Hb| lia].
Qed.

Lemma zlength_rev_append_Z {A} (l acc : list A) : zlength (List.rev_append l acc) = zlength l + zlength acc.
Proof. unfold zlength. rewrite rev_append_rev, length_app, length_rev. lia. Qed.

Lemma c2_out_body : forall out_r (xr : list Z), List.rev_append (List.rev_append out_r xr) [] = List.rev_append xr [] ++ out_r.
Proof. intros out_r xr. rewrite !rev_append_rev, !app_nil_r, rev_app_distr, rev_involutive. reflexivity. Qed.

Lemma c2_out_step : forall s z l sl ip ai ao (o : list Z) x e,
  c2_out (mkC2 s z l sl ip ai ao (List.rev_append o (c2_out_rev x)) e) = c2_out x ++ o.
Proof. intros. unfold c2_out. cbn [c2_out_rev]. apply c2_out_body. Qed.

Lemma c2_y_regs : forall source x,
  c2_left (compress2_body source x) = c2_lf x /\ c2_sourceLen (compress2_body source x) = c2_sl x.
Proof.
  intros source x. rewrite c2_body_eq. destruct (deflate_m (c2_s x) (c2_zc source x) (c2_fl x)). split; reflexivity.
Qed.

(** the branch conditions the loop's code computes, on literal words *)
Lemma sx32_eqb0 : forall v, 0 <= v < 2^32 -> bv_eqb (sx32 (Z_to_bv 64 v)) (Z_to_bv 64 0) = (v =? 0).
Proof.
  intros v Hv. unfold sx32, bv_eqb. rewrite (unsigned_lit v) by lia. rewrite !unsigned_lit_wrap.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  change (2^64)%Z with 18446744073709551616%Z.
  destruct (Z.eqb_spec v 0) as [E|E].
  - subst v. reflexivity.
  - apply Z.eqb_neq. Z.div_mod_to_equations. lia.
Qed.

Lemma land64_id : forall v, 0 <= v < 2^64 -> Z.land v 18446744073709551615 = v.
Proof. intros v Hv. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. exact Hv. Qed.

Lemma bv_ltu_lits : forall a b, 0 <= a < 2^64 -> 0 <= b < 2^64 -> bv_ltu (Z_to_bv 64 a) (Z_to_bv 64 b) = (a <? b).
Proof. intros a b Ha Hb. unfold bv_ltu. rewrite !unsigned_lit by lia. reflexivity. Qed.

Lemma bv_eqb_lit0 : forall e, -2^63 <= e < 2^63 -> bv_eqb (Z_to_bv 64 e) (Z_to_bv 64 0) = (e =? 0).
Proof.
  intros e He. unfold bv_eqb. rewrite !unsigned_lit_wrap. change (2^64)%Z with 18446744073709551616%Z.
  destruct (Z.eqb_spec e 0) as [E|E].
  - subst e. reflexivity.
  - apply Z.eqb_neq. Z.div_mod_to_equations. lia.
Qed.

Lemma zlength_app_Z {A} (l1 l2 : list A) : zlength (l1 ++ l2) = zlength l1 + zlength l2.
Proof. unfold zlength. rewrite length_app. lia. Qed.

Lemma Forall_skipn_c2 {A} (P : A -> Prop) n (l : list A) : Forall P l -> Forall P (skipn n l).
Proof.
  revert l. induction n as [|n IH]; intros l H; [exact H|].
  destruct l as [|a l]; [constructor|]. cbn. inversion H; subst. apply IH. assumption.
Qed.

Lemma rclient_range_shrink : forall LB SP A n n', rclient_range LB SP A n -> 0 <= n' <= n -> rclient_range LB SP A n'.
Proof.
  intros LB SP A n n' H N. destruct H as [H|[H|(b & Hb & H1 & H2)]].
  - left. exact H.
  - right; left. lia.
  - right; right. exists b. split; [exact Hb| lia].
Qed.

(** ** Frames for a call whose every window lies outside the image *)
Definition wout (W : list (Z * Z)) : Prop := Forall (fun iv : Z * Z => snd iv <= AddrU.img_lo \/ AddrU.img_hi <= fst iv) W.

Lemma Forall_disjoint : forall W A n, Forall (fun iv : Z * Z => A + n <= fst iv \/ snd iv <= A) W -> disjoint_from W A n.
Proof.
  induction W as [|[l h] W IH]; intros A n H; cbn [disjoint_from]; [exact I|].
  inversion H as [|? ? H1 H2]; subst. split; [exact H1| exact (IH A n H2)].
Qed.

Lemma wout_disjoint : forall W A n, wout W -> AddrU.img_lo <= A -> A + n <= AddrU.img_hi -> disjoint_from W A n.
Proof.
  intros W A n H L1 L2. apply Forall_disjoint. eapply Forall_impl; [| exact H]. intros [l h] Hl. cbn [fst snd] in *. lia.
Qed.

Section ImgFrame.
  Context {rc : runConstT}.

  Lemma rw_cells_img_frame : forall (m m' : mem) W A cs,
    rw_cells psegs m A cs -> munch W m m' -> wmono psegs m m' -> wout W ->
    AddrU.img_lo <= A -> A + Z.of_nat (cells_size cs) <= AddrU.img_hi -> rw_cells psegs m' A cs.
  Proof.
    intros m m' W A cs H MU WM WO L1 L2. eapply rw_cells_transport; [exact H| exact MU| exact WM| apply wout_disjoint; assumption].
  Qed.

  Lemma aef_cells_frame_out : forall (m m' : mem) W (d : dstate bptr DslZlib.zt DslZlib.zobj),
    aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> munch W m m' -> wmono psegs m m' -> wout W ->
    aef_cells psegs PAEF_BLOCK PAEF_EXT m' d.
  Proof.
    ltac2:(KReplay.run1z (kr_t_ZcC2LoopU ()) [] "#&JYp%1p%2p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1g002;Q10Q11Q!sG%9O1S1:O1pB1!t7$;Q1;g002]S1<g003=!s[$4Dg005US1=g006cS1>g007iS1?O3g0091S1@Q1>Q1?g00:BS1Ag00;OS1Bg00<aS1Cf3f0O7g00>1S1Dg00>LS1EQ1Af4Q!sL$?WS1Fg00@7S1Gg00AAg00BKS1HQ19g00C1S1IQ!uX$2!tb$COS1JQ1GO1O3S1KO4Q1DQ!sy&g00CoS1LQ1BQ1IQ!v/%MO2S1NQ1FQ!t/$DLS1OQ1HQ18g00EVS1PQ1=!u<%f1O4O2O1!sS%Q!sN-FhS1Q!sN6!tX'O3!tW0Q!tR,6O1S1RO2S1S!tR+H:S1T!t&+IDS1Ug00JQS1Vg00KcS1Wg00M:S1X!tB11O2!tF24g00NHS1YQ1<Q1:O1S1ZQ1ZQ!w3$NbS1[g00O<S1\g00O[S1]Q1:f0O2S1^g00P;S1_g00PRS1`Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%Xg00Q1O!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$?S1aQ1]Q1VQ1WQ!%a3-2O4O1S1bO2O2O3!%bE%5Q1C!%b2'QPS1cQ1ag00RZS1dQ1:g00S7S1eg00SSS1fQ1:Q1HQ!%f{$gQ1bO4f0O3O2!%b--O2i204restpB0120!t@$2g00T1S1hf3f5f4O3g00U:S1iQ1Af6f5!s7$VCS1jf5O1Q!%g<&Q1AQ1BQ1Cf7f5O7!%h;$!s+/f0!uA&6!sN$!%fL/7Q!%f4&!%e_'Q!%f&-4!%f&7Q!%e}-4!%e}@7Q!%ej&Q!%ee&Q1U!wD64!%eQ8Q1YQ!%eD&Q1[Q1\Q1^Q1_Q!x4;5!x4%k!x408!x4+Q!x/$Q!x&$Q1eQ!wx&gQ1k!wp9!wh/!uM,8!vWB5!vWE5!vWA8!vW=k!vEf6!vE%l!vE09!vEFl!vECQ1hf7f9f8O3Q!z{%:f9O3Q1jf9!zv8;f9!zv@:!w2B7!w2E7!w2A;!zcK8!zcj9!wD%m!wD0<!wDFm!wDED!su,!uK;m!u9f:!u9%n!u90=!u9Fn!u9AQ1hf;f=f<!yU+>f=!yU%=!yU8?f=!yU@>!xKK;!xKj=!v8%o!v80@!v8Fo!v8C!tWR>!tW%p!tW0A!tWFp!tW?Q1hf?fAf@!wg+BfA!wg%A!wg8CfA!wg;!uAL@!uA%q!uA0C!uAFq!uA9!tF-]Q1:f1O2!tM?A!tM%r!tM0D!tMFrO4f1!tM3Q1hfCfEfD!v`+FfE!v`%E!v`8GfE!v`;!u:-3!u:AC!{E+!u7'G!u7F!sj1D!sj$4f4!uI7FfHfG!uI+IfH!uI%HO1g00WVS1s!tF&JQ1IQ!&&F3!&&R1X1S1tQ1t!s7$t!s%'4!#CH$u!#CiBv!#@w1JQ1LQ1vQ!&$8$w!#9E>H!#9EDH!#9E4S1xO4S1y!tA6RO2S1z!#41GH!y~%{!#442S1|O4S1}!~aTI!sw%~!xf0K!wFD!w8-2Q!w4D20!y\C~!#3W>S21O2S22O2S23O!xj$VS24fKfJfI!v`$KfDf2f1f0Q1Jg00Z@S25O1Q1<Q25!yt$ZlS26Q1f!s3$[JS27!s3+hS28g00\LS29!s;']7S2:g00]VS2;Q2;g00^6S2<g00^VS2=Q1fg00_AS2>!u;$!vLD7!v-1?!s3/@O2S2Ag00_dS2BQ!sy&vO2S2CO4g00`KS2DO7g00`kQ!ts&Q2<O2S2Eg00aMf0f2g00b?g00bYS2Fg00c9S2GO2Q1[Q!s6%Yf0f2O2Q2GO3dg00dE!u<%ddf!w4$S2Hi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3g00eBS2IQ2@!t~$f0i247__arith!sI$4Q1JQ!wQ/Q!wL&Q!wG&Q28!uH,:Q!w3$Q2<Q!w%'e^S2JQ1fQ2CQ!w2,!&3O$3Q!vL,!wGD!s%5!z|%3O1!s$GS2KO2S2LO4Q2DO7Q2EQ2H!vE%!v9%!v0%Q2I!~3'!tu'Q2KO2f0!v,&!sF'g00fAS2Mg00faS2NQ1K!t7$!sU%eO;Q1sQ1yQ23Q!{O,wQ1xf@!{O+!vw]Q2A!vZ$!vx2MO2O3S2O!u[F2@Q1w!uN-!t\a!tV%O!x;-5O1S2PO2S2Q!xV&!wAKwQ2P!w<:wQ2MQ2NQ1x!w26}Q22!w2-zQ1|f<!w2}R!w2%R!w2Jz!w2rRQ!vwTz!vw=z!vw'|!vw1g00goQ1ZQ21f8!w+$!#?t,8!#?t2{!#9z/JQ!#9+D{O4f8!#9+0S2SO4f4!x8,20Q2Sf3!x8n!x/$20O2S2T!x,I20!x,rT!|9,2?O1S2U!#5f'!x=J20Q2U!x=920!x=&2S!x=1O4!s$'!#EY5JfHO7ei252WOpB0125i262WM!s2$6i272MU!s2$7i282A4!s2$8i292LR!s2$9f1f0O2n21110!s#$12!s/&i2:1H!sK$:!#>P$!sQ%i2;1xn20!sV-12;000!sQ%i2<2A3!s2$<!t&'0!t&4!sR'=2A!#?U$=!tV=!sR'>2A1!s2$>!s~E?1d!s1$?i2@1W!s1$@i2A2m'!s2$Ai2B1m!s1$Bo").
Qed.

  Lemma urelro_frame_out : forall (m m' : mem) W, ArmStmtP.prelro_cells0 m -> munch W m m' -> wout W ->
    ArmStmtP.prelro_cells0 m'.
  Proof.
    intros m m' W UR MU WO a Ha. rewrite <- (UR a Ha). unfold D17b.DU.RDriver_iface.PRELRO_LO, D17b.DU.RDriver_iface.PRELRO_HI in Ha.
    apply MU. unfold wz. rewrite unsigned_lit by lia. apply outside_of_forall.
    eapply Forall_impl; [| exact WO]. intros [l h] Hl. cbn [fst snd] in *. lia.
  Qed.
End ImgFrame.

Section C2.
  Context {rc : runConstT}.
  #[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
  (** the deflate contract over the zc stream at the trivial trep (                    (a),       ) *)
  (* C1 rider (                   ): DEF's stream is at the zc hooks AND a Z_NULL gzhead (srep_def_zc0) *)
  Hypothesis DEF : ZdStmt2DU.deflate_stmtU ZcRep0U.srep_def_zc0 (fun _ _ _ _ => True).

  Variables (inb : list Z) (src dst dl dlc : Z) (LB LBx : list block) (L : N -> option block)
            (st : PState) (d : DS) (lo SP sp0 ab : Z) (errv : word) (m0 : mem) (frb : list byte) (B : list N).
  Hypothesis H_SP : SP + 160 = sp0.
  Hypothesis H_ATL : ATOP <= lo.
  Hypothesis H_LO : lo + ZD_STACK_U <= SP.
  Hypothesis H_AL : SP mod 16 = 0.
  Hypothesis H_AB : sp0 <= ab.
  Hypothesis H_AB47 : ab <= 2^47.
  Hypothesis H_INB : Forall (fun b => 0 <= b < 256) inb.
  Hypothesis H_INL : zlength inb < 2^31.
  Hypothesis H_SRC : 0 < src.
  Hypothesis H_DL : 0 <= dl < 2^31.
  Hypothesis H_DST : 0 < dst.
  Hypothesis H_DSTIMG : dst + dl <= AddrU.img_lo \/ AddrU.img_hi <= dst.
  Hypothesis H_DSTAB : dst + dl <= ab.
  (* the source from the byte below it (E7.0c's input clause,                    ) *)
  Hypothesis H_RSRC : rclient_range LB sp0 (src - 1) (zlength inb + 1).
  Hypothesis H_SRCAB : src + zlength inb <= ab.
  (* the dest from the byte below it (E7.0e's output clause,                     /       ) *)
  Hypothesis H_RDST : rclient_range LB sp0 (dst - 1) (dl + 1).
  Hypothesis H_RDLC : rclient_range LB sp0 dlc 8.
  Hypothesis H_AP1 : src + zlength inb <= dst - 1 \/ dst + dl <= src - 1.
  Hypothesis H_AP2 : dlc + 8 <= dst \/ dst + dl <= dlc.
  Hypothesis H_SUB : forall blk, In blk LB -> In blk LBx.
  Hypothesis H_BLK : forall b blk, L b = Some blk -> In blk LBx /\ ~ In blk LB.

  (** the dest itself, from its client range from the byte below *)
  Lemma c2_rdst : rclient_range LB sp0 dst dl.
  Proof.
    pose proof (rclient_range_sub _ _ _ _ 1 dl H_RDST ltac:(lia) ltac:(pose proof H_DL; lia) ltac:(lia)) as R.
    replace (dst - 1 + 1) with dst in R by ring. exact R.
  Qed.

  (** the model's bookkeeping across passes (input = |inb|, output room = dl; after the first pass nothing is left to
      refill) *)
  Definition c2_book (x : c2st) : Prop :=
    0 <= c2_in_pos x /\ 0 <= c2_avail_in x /\ 0 <= c2_sourceLen x /\ c2_in_pos x + c2_avail_in x + c2_sourceLen x = zlength inb
    /\ 0 <= c2_avail_out x /\ 0 <= c2_left x /\ zlength (c2_out x) + c2_avail_out x + c2_left x = dl
    /\ (c2_avail_out x = 0 \/ c2_left x = 0) /\ (c2_avail_in x = 0 \/ c2_sourceLen x = 0)
    /\ Forall (fun b => 0 <= b < 256) (c2_out x).

  (** the memory at a pass boundary; [ai] / [ao] are the cursor cells' avail values (the pass's own after its refills) *)
  Definition c2_mem (x : c2st) (ai ao : Z) (m : mem) : Prop :=
    ZdRepU.srep_def_h ZRepU.HK_ZC m L (fun _ => None) SP (c2_z x) (c2_s x)
    /\ zs_cursors m SP (src + c2_in_pos x) ai (dst + zlength (c2_out x)) ao
    /\ rw_cells psegs m dst [CB (length (c2_out x)) (to_bytes (c2_out x))]
    /\ (exists junk, rw_cells psegs m (dst + zlength (c2_out x)) [CB (Z.to_nat (dl - zlength (c2_out x))) junk])
    /\ mem_inv psegs m /\ stk psegs m lo SP /\ ArmStmtP.prelro_cells0 m
    /\ bytes_at psegs m src (to_bytes inb)
    /\ rw_cells psegs m (SP + 112) [CB 48 frb]
    /\ wr_at psegs m SP 112
    /\ rw_cells psegs m dlc [C8 (Z_to_bv 64 0)]
    /\ RHEAP st LBx m /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m d /\ rw_cells psegs m RERRNO [C4 errv] /\ rauxv_ok m ab
    /\ rpres LB sp0 (ZcStmtDU.zcX dst dl dlc 0) m0 m
    (* E7.0f (deflate_stmtU r12): the header progress against the zc stream's record (gzhead 0); init gives it
       (hdrp_LM), each deflate call keeps it *)
    /\ DeflateHdrpDef.HDRP (hd_lookup (zt_heads DslZlib.zt_init) 0) (c2_s x).

  (** the refills, from the bookkeeping: the call's input is the rest of the source, its room the rest of dl, and the
      flush is Z_FINISH (sourceLen fits one refill) *)
  Lemma c2_refill : forall x, c2_book x ->
    c2_in_pos x + c2_ai x = zlength inb /\ c2_ao x = dl - zlength (c2_out x) /\ c2_lf x = 0 /\ c2_sl x = 0
    /\ c2_fl x = Z_FINISH /\ 0 <= c2_ai x /\ 0 <= c2_ao x.
  Proof.
    ltac2:(KReplay.run1z (kr_t_ZcC2LoopU ()) [] "#&;Op%1p%2p%3p%4p'2g00hIg00iaf0O1g00>1S10g00eBS11g00ddS12g00k:S13f1O1O2Q10Q11Q!s=$lUS14!s=5n2S15!s=+g00NbS16g00SSS17g00CoS18Q18Q!s{%Q!sk,!s]&g00IDS19Q17p,3inbO2S1:O3!t4/oPS1;!tK410nS1<!s=-6Q17Q!t<&9Q17g012GS1=!sI'!si+!s[&p,2dl!t8$g013\S1>!sj'!sP$Q12O3!s8'<!s8+!t;&!sR+4!sR45!sR-g0146S1?!s?$7!u4+f0O2S1@g014WS1Af0g00C1S1Bg0011S1CQ!s%7g001VS1DO1O1S1EO1S1FO1S1GO1!s$+2O2i201bpB0120S1HQ!uw&3O2!s$1!vR13f2O1g0153S1If2!vG%!wN'6!vl%6GS1J!sN&7[S1K!v`$!w3%Q1=!s\%O2!s[188S1Lf2!vB+!s@,9LS1M!s@8:`S1N!t7&<4S1O!x~-Q!tm,!s5%J!tF+!s$+f!sR+3f3!yM0Q14f4!s825!s8-!yZ/3f4!zp%!sE&!sN+!z]/Q1;!sw4<!sw:!vF'!sD&!s_+!sV&!zN,!yu-!sK$!zI24!zI<!sR35!sR0!zD%H!tQ'!y$9!vD'5!vD45!vD:5!vD%!sE&!sN+!vD3!sw3<!sw:!vD'!sD&!s_+!sV&!vD:5!vD45!vD<!sR35!sR0!vD-5!vD5!t}13f6O1Q1If6!uj1!sG%J!sD%!|53!sR$!|50Q1L!sQ%!s;1M!s;7N!s;%!{y3!tO&!s5%J!t2+!s$+!{y,4f7!xI48!xI:8!xI%!sE&!sN+!xI38!xI48!xI@!sD&!s_+!sV&!xI:8!xI48!xI<!sR35!sR0!xI-8!xI:!v0'9!v0:9!v0%!sE&!sN+!v039!v049!v0@!sD&!s_+!sV&!v0:9!v049!v0<!sR35!sR0!v0-9!v03!t{13f:!{Q%:!uh1!sG%J!sD%!{Q3!sR$!{Q4:!{Q7!s;6N!s;%!{Q3!tO&!s5%J!t2+!{Q65f;!x5:<!x5%<!x5'<!x59<!x54<!x5@!sD&!s_+!sV&!x5:<!x54<!x5<!sR35!sR0!x5-<!x5A!ut$=!ut%=!ut'=!ut9=!ut4=!ut@!sD&!s_+!sV&!ut:=!ut4=!ut<!sR35!sR0!ut-=!ut1!ty13f>!{%%>O!{%8>!{%7!sR$!{%4>!{%7!s;6N!s;%!{%3!tO&!s5%J!t2+!{%0!wy1?!wy%?!wy'?!wy9@!wy4@!wy@!sD&!s_+!sV&!wy:@!wy4@!wy<!sR35!sR0!wy-@!wy6!uE'A!uE4A!uE@!sD&!s_+!sV&!uE:A!uE4A!uE<!sR35!sR0!uE-A!uE/!z>3B!z>%B!z>9B!z>7B!z>8B!z>7!s;6N!s;%!z>3B!z>1BO!#6A;;fC!wJ4D!wJ@!sD&;!s/'!sV&!wJ:D!wJ4D!wJ<!sR35!sR0!wJ-D!wJ4!u1'E!u1@!sD&;!s/'!sV&!u1:E!u14E!u1<!sR35!sR0!u1-E!u1,!yS3F!yS%F!yS9F!yS7F!yS8F!yS7!s;6N!s;%!yS3F!yS1F!yS=<fG!w6@H!w6'!s/&<!s/%!w6:H!w64H!w6<!sR35!sR0!w6-H!w6;!tu-I!tu'!s/&<!s/%!tu:I!tu4I!tu<!sR35!sR0!tu-I!tu'!y'3J!y'%J!y'9J!y'7J!y'8J!y'7!s;6N!s;%!y'3J!y'1JO!#:pA!t['K!vz'!s/&<!s/%!vz:L!vz4L!vz<!sR35!sR0!vz-L!vz0!t<-M!t<4M!t<<!sR35!sR0!t<-M!t<%!x63N!x6%N!x69N!x67N!x68N!x67!s;6N!s;%!x63N!x61N!x67!vA-O!vA4O!vA<P!vA4P!vA9P!vA-!sf-Q!sf4Q!sf9QO1!ua0!w#$R!w#%R!w#9R!w#7R!w#8R!w#7!s;6N!s;%!w#3R!w#1R!w#@4fS!uk4S!uk9TO1O3g01=Mg00O[S1P!u<&UO1O2S1!vJ$1!#e#$fAS1RQ1QO1O2g01>2S1SQ1BQ1CQ!#b<&TQ1Bg00X1S1UQ!s%,!sG'!s$'S1VO2S1WQ1A!uG$TO2S1X!uU'VO2!s?%g01>ZS1YQ1T!s<$S1ZO2pB1000S1[!s/'\!s^'!sl$]g01?7S1^g01?SS1_!sc%f1O3pB0000i212HapB0121S1`Q1]Q1^!si'!t-+pB1!sF$ag01@7p,2SP!ua$GO1S1bO2S1c!sZ%!sA$!wa,b!s1'g01@h!s^&!sV$dO2S1e!t++!u1$fQ1S!tn$BQ!vN0!vl&gO1S1hO1S1iO1S1jO2S1kQ!vG,j!vG'Q!vB&!sH$l!vB,m!s/'n!u]'!v,%j!v,,!v#'o!v#1l!v#3pg01AH!uG/qg01AiS1r!y{'b!yw$S1sO1!s9%!sT&8g01BBQ1bg01B_!si/tO2Q1dO2O3!tw'ug01C<!sJ/v!uY'!s4$w!{|$e!s:$d!s:$!ud,xg01Cc!sb/y!sN$!tf$!~v%!s4%d!wk&d!s?$!sg,zg01DJ!sg/{Q1s!uU't!uU$!sR'|g01E0!sR/}!sR-d!y,%!sT+~!se$7!tA$7p,4H_DL!~>+!#:T$2S20Q1A!#3S%!s6$1O2S2!u/$20Q2!}?&Q1RQ!}\+d!~f$1!~^$!sJ$f:g00b?S23g01EVS24g01F<S25!vb'O2Q1weO1S26!tP+f5O2S27Q1Af5!sK&S28f>Q23Q24Q!sc&T!sc%XeS29O1S2:Q1mfBQ!s3%;Q1[Q!#qs$OS2<g00Z@S2=O1g002]S2>Q!s3%1F]S2?Q17f!uT$@g00[JS2AQ17!sE$G;S2Bg00\LS2C!s;&0]7S2Dg00]VS2EQ2Eg00^6S2Fg00[hS2GQ!sQ&Q2DQ!sG$Q!sB$^VS2H!tc%_AS2I!vS$!uR$Jg00_dS2Kg01G_S2L!sA$DO2S2MO4g00`KS2NO7S2Og01HBS2PQ2EO1Q2OO8g00`k!tA,FO2S2Qg00aMf0f2Q23g00bYS2Rg00c9S2SO2Q16Q!s6%Yf0f2O2Q2SO3dg00dE!td%f1O3O4S2Ti224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!}~$5!sr$@!xC&1!}z05f0!yQ0k!yQ%fEO2i267__arith!s{$6i277__sat52!s7$7i28!s7%49!s7$8i292H0!s2$9i2:2H5!tO$:i2;2H4!s2$;f1f0O2n20010!s#$12!s/&i2<1a!sc$<i2=1r!s1$=i2>1q!s1$>i2?2H3!s2$?i2@2H!tV%@i2A2H1!s2$A!tK'B1H!s1$Bi2C!ts&8!s7$C!ty'D!uC&!t~%Di2E!s7&!sp%E!uZ'F4cst!t[%F!|{'9!#;V-O2S2UeQ2Ug01HdS2VQ14fV!#<H$2Q2R!|>$Rf0O2S2W!xb%Q!sK%W!sK&f0O3Q2R!sB0Y!sB/!#>H'2R!|3$!s-%g01IAS2Xg01I^S2YQ15fZO1O2Q!s2+n!w+'20000Q14!s;5S2ZQ1KQ1:Q13!se%S2[!#>c'!t?'1K!sx&Q2ZO2!t+:2O3O2i2G2EI!yt$Gf1!uJ0X!uJ&S2\!{Q$!vd$!#zh$!sL&!y4%S2]!sF&6Q17f!{m$S2^!#66%2_!s>&1f0O3S2`!sd,!{E$S2a!sd$S2b!sX%Q2b!sX&3f2O3S2c!s>%g01K6!t@%f1!zP0!s-%0i2H1m!zu$Hi2I1n!s1$IS2d!u/&2_!u]$H!s+$IS2ef!w%'!}r&S2f!#8K&!s='O3S2gQ2X!wj&[!wv%RQ!y1,!sA'\!#7i$!y10!sB'^!sB+!y15!sG$_!xU5h!xU,_!zv$!#D7'K!sX&Q2hO2!x5+J2LT!uP$J!x5,!tN']!y>%i!x59X!vs%!sC&Af!#3|,S2jQ1A!sF&!sU+!sG$!w{&k!w{'kQ1A!wx$2!wu,V!wu?!wp%!wk'l!wk'j!wk1mf0!vB,f1!tp$!s7,O2Q1WQ1\Q1`Q1aQ1cQ1fQ1kQ1nQ1oQ1pQ1qQ1uQ1vQ1xQ1yQ1zQ1{Q1|Q1}Q!#=g8!#=B/!ws+Y!wS,n!wS6nO1Q2Y!wS+!#=_&Q26Q28Q2:Q1mQ2;Q1[p-0!wE'!s%6g00?WS2nQ2=g01L6S2og01LbS2p!#3F$MKS2q!sO%PRS2rQ!s%=g00Q1S2sO1O1S2tO1S2uO1S2vO1S2wO1S2x!sA%yO1S2zO1S2{O2S2|Q!t;'N4S2}!s1&]!s-%O>!#FV$2S2~Q!tX$Q2zO2O3S30!s^%!s<'uO2S31!s:1tO2S32!s4'sO2S33O3O3S34O3O3g01O\S35O2S36Q!u|$Q36Q2<Q2!#lJ$3Q!#?h+PHS3!vT$!s+5!#@$$6O2S38f9g00ZlS39Q17O1O4f3!sF&4O2S3:O4f1!sc68O2S3;f9Q!s^,9!sA&!tm$<O4!s9$!tK;7O2S3=!sf2!s2,2!sY69O2S3>!sY;O4O4Q!#B?%Q2B!#Ab6Q!#Ay8Q2H!t3$JQ2KQ!#AZ%CQ1g!x4$3?O4Q2NO7Q!#AR'!t&W!#Bs$!#Ln1!s%hi!#Q$-!s$OS3@O2g01PfS3A!un'EO2S3B!ui&S3C!ula!sz%GO2S3Dg01QMS3EQ2J!t,+F!t,a!ww/!v'%EO1S3G!x#%H!x#Ig01R4S3I!uU\UQ1F!t@%JQ!uU/!scHCQ!t}'K!sc0S3LO7S3M!v?_g00e^S3N!|V$!s+%HQ3JO3Q3KO3S3OQ3EQ!{Fj!wQ$3K!u4+P!sug!v',Q!su`!uy/!w{,!#7L$3RQ3DO3Q3BO3!wH$!~^+!sF&S!v>nR!uG+T!suc!}i,!$@N$!#YE'3!#]i$3V!u-g3SQ3Ag01RXQ!#4t+TO2g000S!#4&$3!uJ+W!t9'g01S;S3X!t#7f;O6O8!s$9Q2QQ2TpB212!#Lw$!#M1$!#M~$5i2K4__x2!s4$Ki2L4__x3!s4$Li2M4__x!sP%Mi2N4__x!#Nj$Ni2O4__x6!s4$Oi2P4__x7!s4$Pi2Q4__x8!s4$Qi2R4__x9!s4$Ri2S4__p!#Q%$S!#?}@!#QA%4O2S3YQ1AQ3@f3O2S3Z!#Hv%7!#c-%!sM$;O2!#cM'f:!#cH,f;!#Gv$3[!#Dz$1!#m$%f=f;O2f<O2f9!sl+=O2S3\Q3\!sP09f=O2f:O2f8!sP+:!#_#&f=!s0$f;Q1lO2fE!#S>'!s+e125!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$Sf0!#Ds8u!#Ds5uO!#Ds/!#Qm+!sS$Q1<!sH$1;!s,%4fuO1p,2dlp,3src!sh'!t'%Q1:f5fEfJfOfUfYf]fafefqp,5H_SRC!s-$INLOF!zB$6!#SC$!#Sq$!#TA$!#U`$!#UZB!sR$<!s+$=!s+$>!s+$?!s+$@!s+$!#U9%!s+$B!s+$C!t6-D!s+$E!tN-J!sP%!vU9^!~\%]!vX2^!vX1e!u,$J!#Kv&ig01S_S3^O3!#JK~!#JK'15flO1!u',l!xZ6!sG$!s,$!#JSE!}B0!#G>$2o!#H%%32!#H2&}!s+$!#He'rQ2s!vL%_O3Q33O3S3`O3Q35O2!sk3!sb+32O3!t#'_!s[&a!s[+!#HW+S3b!#HZ&!#FC/2O2S3c!#Gy+!#F=$f3!s624Q3:!#FRf!#8q$hO2S3d!#?G1e!#<Bk3RQ3dO3Q2M!#<2$!#;z3g01T?S3f!u7VMQ3Eg01TcS3gQ!#:0%R!#9k,h!tuBg!sl&!tj'!uw+O7S3i!#9lD!#9d$!#9\$!#9T$Q!#8F/6Q17f3!#7]%j!#71/3f4O2f1O2f!#uR-f2Q1K!sB%!{X-f2f2!{N+!#6YFS3k!#Z:$s!#5$$!s,$:Q15fsO1fHfcO!#4a$!#4g~!#4gM!~Z0^O1Q!#4P7!#[N&!#4T0n01!#X`$20101f0O!#cV$!#5]$!tv%G!tR%!#\&1!#Z|+YO!#a{+Y!#\733l!#49+!sP$S3m!tl2YO1Q3l!th2G!#6>&\Q!#69$!y%%!#[|']!s=&rQ2^O1!x>%S3n!s7$`O!#\q'a!sM$S3o!sH%Q3o!sH$c!sY'g01UF!#`d@T1y!t`$Ti2U1x!s1$US3p!t`&3n!yJ$!#^:$US3qQ2f!t1$gO1!#|>/[!#`_%!wq,!s8,!x-+4f\!#7b-\!#7b05!sD%!{u$rO2f7!s]22O3g01UgS3s!sz0]!sz/]!sz3]!sa&O2f2f0O1O2i2V2B!{1%Vf0O1Q3r!#:Y~!#:Y+4fk!ty/k!ty3k!ty,!#:MW!#:D2vO2S3tO3S3u!#9n&1Q!#[\$!#:H73t!#:Q31!#:}%!#:E5!#:B1!s+&:f2!#Y[,1!#:Y%3O2S3v!#:0Cg01VF!#88Y!#:>-wO6!#:@`B!sw2x!#;7n!#9F$B!#;79!#P3^B!srKO!sH+!#<H93hQ3xO7!#MwJ!#;14S3yQ1!#;43!#o~$S3zg01Vj!#4c%!sA%4!sA&{!{v'8Q18f4f2O2f5O2f3!#KZ'6O2S3|Q3Y!#;_+5Q1Kf6f7!|^,f8!#;X8!#KEIS3}f0Q15fr!#;j$r!#;j%4frO1fGfEfbfffjO!#:`$!#IY~!#IYO!#5%&!t:-!t9%11!t<'!#;63!#v^%!#:V-5!#vp&!#:N+!#<8%1!#<81!st%!#NF,1I!#x=$!#5;&V!#5;0M!#x[&!~p$~eQ3~Q2VQ1;!#xN'!#r^0!sA$!#v%&!#xi4;!#sO&!#xi>!#=b&<!#sg&!s2'!#wY2;!s;5S40!$9v4!sm$!uL-!#xf-!t#$Q40!#Pb$[!#xf;W2E!#R6$W!#xf/;!#{2'S41!#s:$2dQ!#vK$;!#<A%f1O3S4!#U<'!s='O3S43!ub,\O!#vK9<!#;j$!#vK7<!#rU$!#vK<<f`!vA54!vA5`!vA2!v9%`O1Q44!#F'-!#vO5<!#Q?%45!uv&lQ!#tV'!si$!#tV-!s7$!#tV~!#tV2!u^2o!u^%S46!ua2oO!#tcgQ!#=|5!#Q9'{!xQ%!s<%!#sa%Q!#s22yO!#rs'xO2O3O!#=d+S4!t''47!#=pD!s+/=f:!#=|,3Q!#rJ53>!sJ0:Q38O4!s/%!sv5;!sR3<!#r#9:O2!sQ3!#q|N!#bG+!sH<!#nv`3H!#l71!t<B!#fKC!#l6`!#Sr3H!#?as!t00D!#m;+!t0$!#gpJ!#lcD!#l6a!#AW%D!#CX&48!suc3A!#ogl!#kX+UQ!#kK$!t#3!#j09<!#j0Z!#C74!s+$N!s+$O!s+$P!s+$Q!s+$Ri2X5__x1!$,-$X!s+$!#iOC7Q1Af0Q1lO2Q3ZQ3[Q3YQ1>Q3[!#6%$f<!#5t%Q!#Cy-6f>O2f7O2f5!#6R+!s@$<f=O2!sD$!#iA+?O2S49Q!s%%!#hx$!s9$:Q4:fF!#D'C!s+M!#htZX!s+$!#hz4!#9?1v!#;:$;!#;z3vO!#i/1;!s9$15!s,%4!s,%3fvO1p,3dst!#i$&:!sd'4;!t:$f4fEfJfPfRfZfffjfnfrp,5H_DST!#i1&O!#CV$!#i%~!#i%h!v\2_!#<u&<!v\2_O!#i3=45Q!#i-~!#i-0<fmO!$Wr5m!#A_7!sQ$!s,$!#i8R!#gb3!#gC02!#T\24!#<;,!s2-!#=e$!#T`DQ3L!#:>oK!#g2>Q!#eLY!#cv$;ftO1!w?,tO!$cU&Q1<ftO1fHfX!#d$~!#d$_!{0%!{E8!#I'&!{I1!#d$EW!tR%Q!#d$8<!$F},<!$Fh54=!{35Z!}='>!tv2ZO1Q4=!tr2!#K^&41!}=%3pQ3qQ42Q1rQ43O!#b>-;!#a8'!v/,!s8,!vD+;!#aB%!te2]!te'?!sf/!#aO&S4@O2f<!sj22O3Q!#bF/;!#h5$!t&3^!t&'A!t&/^O!#bS4Y2B!#~k$Yf0O1Q4@!#3~~!#3~+;!#v-%!u-2l!#3~2<!sN%!#3rB3yQ!#Xi$<!#mN$!sv's!|]-;fs!#Xs%Wf[f_!#Xs~!#XsYY!#XsA!|%4!#Vh%!{?/<!$KK'!{7+!#Xs9!st%!#Xs-J!#X=$!w[3W!w[3L!#Xe&3O2S4BeQ4!tb/I!#Xh$!#Ya&XO!#Ya1X!|058!#ng%Q1I!#o@%!$k93Y!th7Y!th,!sQ+L!#[l'!s;-M!s;7N!s;%!$k92!tO&!s5%J!t2+!$k9+1!u`,ZO1Q!$SQ,1M!#mv6J!#mv%!u32\!vu5\!v9:!~Z$I!#38$!v95]O1Q!#3K$!u{-]!u{7!s;6N!s;%!u{3]!u{1]!u{44!tN,^O1Q!#3o-L!#8O$!#p#$WG!s:$2!s+$!sF$!$X#&WeQ2V!#eR$!%N:$XCQ1O!#]/2OO3i2Z1z!{1$ZQ2!#tC$OO2Q1Mf`O1f4O6!uB,`!uB&S4CeQ4Cg00WVS4D!vk0a!vk%a!vk9a!wq7a!wq'S4E!w+0a!u_&S4F!w/0!s>,G!w20a!tn+H!w50!t/$S4I!w8,!s8&JO2S4KO2S4LO2S4MO2S4N!#\H~1!vJ0o!vJ%o!vJ+!#CvF!#[`'3`!#qU1S4O!#D62c!#CX%S4P!$+G_3SQ3E!$%T%!#o4%!#Re3!#CyD2MQ3S!#Cn%!$@&&!#CaN!u{,!vd$f1!$%@$0!~E/8f1f2!#mQ$!#O,:f0Q1:Q1I!#M\,fKO4!tD$!#D4~!#D4N4DQ4EQ4N!zI~!zI'J!zF$46!z=I!yz-!yjE3h!#I=+h!xX_0Q1K!xG%O3S4Q!xn13O2!x[@!#Rj%Q1J!xY$G!xY~!xY[FQ4M!xY~!xY'L!#3y$2!xYC!xS-2@!xSDw!xS,w!xSCS4RQ17Q3z!x1,!x'2S4Sf0Q1L!wr$FO!sj%!wr~!wrTGQ4L!wr~!wr'M!wrG4RQ!vM%M!vM$J!vM~!vM[HQ4K!vM~!vM'N!vM%O!#4tE!#;m9!#XU&!$A8`M!#Wl/S4!#l[+4T!#5XH!#5O0!#uO$!|:%f!#5>7f0Q1OQ1N!xp$EO!sx%!xp~!xpTIQ4J!xp~!#Cn+oO1!#^rK1!$5`Cw!#9c$U!#vb&uQ!$j4$!$5]7!sM/!$65+aO!$5]8S4V!#vnD<f5!#`6,!s2-S4Wf5!#`r15Q3v!#`P&!sk/c!sk3!s\3!$ImgM!#DL+!#=R$3GO2S4XQ3?!#DW5!#9=9!$dA83eQ3F!#t]n?!$J[$!$_l$EQ4X!tnJ!#sDd2KQ3d!t<4O!#qubQ!{=24QQ1>Q!$5j&f5!#VI%!#K@,8f4f5O2f6!$5y/7O2S4YQ4YQ27!#p$^!$5Z$!#ng3!#HB+fKfR!#nK$O:!uW$!#eQ~!#eQO!#4R~!#Q0%!#4RQ!#3/@!}},c!~</!s+%:!#3F:!#3+4!s+%v!sW;f5Q4W!#3+o3VQ3H!~yM!$%FaO!$#~}!}ut!#L_/!$Td%>Q3jQ3{!#{{34!$@v,3|Q3|!}qe4;Q!#y9%!#yk$!#MQ0fVfZf^fb!}o~!}oV!#:a$!s$%i2[2FL!s>$[i2\2LF!tZ$\i2]2A!$$s$]!tf21!%;I-^2S!we%^i2_2AI!s2$_!sX=!t8$]!s+$_i2`2ZO!s2$`i2a3B!$%q%!%LF$V!sk?0!u[$012Y!sLCi2b2B!#iH$b!sR+1!sR;c2B!$nH$c!sREd2B!zd%d!sREe2B!{>%e!sREf2B!$pF$f!sREg2B!$q$$g!sREh2B!$p<$h!sRC!s+$Uo").
Qed.

  (** where a client byte of [LB] lies: the caller's frames, the image's client statics, a caller block *)
  Lemma rcr_where : forall A n a, rclient_range LB sp0 A n -> A <= a < A + n ->
    sp0 <= a \/ (AddrU.seg2_lo <= a < AddrU.img_hi) \/ (exists b, In b LB /\ blk_addr b <= a < blk_addr b + blk_size b).
  Proof.
    intros A n a H Ha. destruct H as [H|[H|(b & Hb & H1 & H2)]]; [left; lia| right; left; lia| right; right; exists b; split; [exact Hb| lia]].
  Qed.

  (** what every window of a call's footprint satisfies: outside the image, below ab, a write that keeps the heap, and
      apart from the frame's rest [SP + 112, sp0) *)
  Definition c2P (iv : Z * Z) : Prop :=
    (snd iv <= AddrU.img_lo \/ AddrU.img_hi <= fst iv) /\ snd iv <= ab /\ rclient_write_ok LBx iv
    /\ (SP + 160 <= fst iv \/ snd iv <= SP + 112).

  (** the footprint of a deflate call on the stream at [SP] writing the rest of dst from [dst + k] *)
  Lemma c2_win : forall (m : mem) (ids : list N) (k cap : Z),
    RHEAP st LBx m -> 0 <= k -> cap = dl - k -> k <= dl ->
    Forall c2P ((SP, SP + ZSTRM_SIZE) :: blk_ivls L ids ++ [(dst + k, dst + k + cap)] ++ [(lo, SP)]).
  Proof.
    intros m ids k cap HP K0 EC KD. subst cap.
    pose proof (@ATOP_lo rc) as AL.
    assert (SPB : AddrU.img_hi < ATOP /\ ATOP <= lo /\ lo + 16384 <= SP /\ SP + 160 = sp0 /\ sp0 <= ab).
    { pose proof H_LO as X. unfold ZD_STACK_U in X. clear - AL X H_ATL H_SP H_AB. lia. }
    clear AL. unfold c2P, rclient_write_ok. constructor; [| apply Forall_app; split; [| apply Forall_app; split]].
    - cbn [fst snd]. unfold ZSTRM_SIZE. clear - SPB. split; [right; lia|]. split; [lia|]. split; [left; lia| right; lia].
    - apply Forall_blk_ivls. intros b blk _ Hb. cbn [fst snd].
      destruct (H_BLK b blk Hb) as [IX _].
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blk HP IX) as (_ & _ & _ & R4 & R5).
      split; [exact R5|]. split; [clear - R4 SPB; lia|].
      split; [right; right; exists blk; split; [exact IX| split; apply Z.le_refl]| right; clear - R4 SPB; lia].
    - constructor; [| constructor]. cbn [fst snd].
      pose proof H_DSTIMG as DI. pose proof H_DSTAB as DA. pose proof c2_rdst as RD.
      destruct RD as [X|[(X1 & X2 & X3 & X4 & X5 & X6)|(b & Hb & X1 & X2)]].
      + clear - X DI DA SPB K0 KD. split; [lia|]. split; [lia|]. split; [left; lia| left; lia].
      + clear - X1 X2 X3 X5 X6 DI DA SPB K0 KD. split; [lia|]. split; [lia|]. split; [right; left; lia| right; lia].
      + pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HP (H_SUB b Hb)) as (_ & _ & _ & R4 & _).
        split; [clear - DI K0 KD; lia|]. split; [clear - DA K0 KD; lia|].
        split; [right; right; exists b; split; [exact (H_SUB b Hb)| clear - X1 X2 K0 KD; lia]| right; clear - X2 R4 SPB K0 KD; lia].
    - constructor; [| constructor]. cbn [fst snd]. clear - SPB. split; [right; lia|]. split; [lia|]. split; [left; lia| right; lia].
  Qed.

  (** the refills store into the stream's two avail cells only; everything else of a pass boundary is kept *)
  Lemma c2_mem_refill : forall (x : c2st) (ai ao ai' ao' : Z) (m m' : mem),
    c2_book x -> c2_mem x ai ao m -> munch [(SP + 8, SP + 12); (SP + 32, SP + 36)] m m' -> wmono psegs m m' ->
    mem_inv psegs m' -> stk psegs m' lo SP ->
    rw_cells psegs m' (SP + 8) [C4 (Z_to_bv 64 ai')] -> rw_cells psegs m' (SP + 32) [C4 (Z_to_bv 64 ao')] ->
    c2_mem x ai' ao' m'.
  Proof.
    intros x ai ao ai' ao' m m' BK MM MU WM MI' ST' AI' AO'.
    pose proof BK as (_ & _ & _ & _ & B5 & B6 & B7 & _).
    destruct MM as (SR & CUR & OPRE & (junk & OROOM) & MI & ST & UR & INB & FRR & WRS & DLC & HP & AEF & ERR & AUX & PR & HD).
    pose proof (@ATOP_lo rc) as AL.
    assert (SPB : AddrU.img_hi < ATOP /\ ATOP <= lo /\ lo + 16384 <= SP /\ SP + 160 = sp0 /\ sp0 <= ab /\ ab <= 2^47).
    { pose proof H_LO as X. unfold ZD_STACK_U in X. clear - AL X H_ATL H_SP H_AB H_AB47. lia. }
    assert (ZO : 0 <= zlength (c2_out x)) by (clear - x; unfold zlength; lia).
    assert (ZOL : zlength (c2_out x) <= dl) by (clear - B5 B6 B7; lia).
    assert (WF : Forall c2P [(SP + 8, SP + 12); (SP + 32, SP + 36)]).
    { unfold c2P, rclient_write_ok. constructor; [| constructor; [| constructor]]; cbn [fst snd]; clear - SPB;
        (split; [right; lia|]; split; [lia|]; split; [left; lia| right; lia]). }
    assert (WOUT : wout [(SP + 8, SP + 12); (SP + 32, SP + 36)])
      by (eapply Forall_impl; [| exact WF]; intros iv (P1 & _); exact P1).
    destruct CUR as (CNI & CAI & CNO & CAO).
    assert (CNI' : rw_cells psegs m' (SP + AddrU.o_z_stream__next_in) [C8 (Z_to_bv 64 (src + c2_in_pos x))]).
    { eapply rw_cells_transport; [exact CNI| exact MU| exact WM|]. cbn [disjoint_from cells_size csize].
      repeat split; clear - SPB; lia. }
    assert (CNO' : rw_cells psegs m' (SP + AddrU.o_z_stream__next_out) [C8 (Z_to_bv 64 (dst + zlength (c2_out x)))]).
    { eapply rw_cells_transport; [exact CNO| exact MU| exact WM|]. cbn [disjoint_from cells_size csize].
      repeat split; clear - SPB; lia. }
    assert (SR' : ZdRepU.srep_def_h ZRepU.HK_ZC m' L (fun _ => None) SP (c2_z x) (c2_s x)).
    { apply (ZdLawsHkU.curf_hk ZRepU.HK_ZC m m' L (fun _ => None) SP (c2_z x) (c2_s x) ltac:(cbv; discriminate) SR).
      - intros a HA. apply MU.
        assert (AR : 0 <= a < 2^47 /\ ~ (SP + 8 <= a < SP + 12) /\ ~ (SP + 32 <= a < SP + 36)).
        { destruct HA as [[HS HC]|(b & blk & _ & Hb & Hr)].
          - unfold LibRepP.fp_strm in HS. unfold ZdLawsU.cur_ivl in HC.
            match type of HS with _ <= _ < _ + ?c => assert (E112 : c = 112) by reflexivity; rewrite E112 in HS end.
            clear - HS HC SPB. lia.
          - destruct (H_BLK b blk Hb) as [IX _].
            pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blk HP IX) as (R1 & _ & _ & R4 & _).
            clear - Hr R1 R4 SPB. lia. }
        rewrite wa_unsigned by (clear - AR; lia). cbn [outside]. clear - AR. tauto.
      - exists (Z_to_bv 64 (src + c2_in_pos x)), (Z_to_bv 64 ai'), (Z_to_bv 64 (dst + zlength (c2_out x))), (Z_to_bv 64 ao').
        unfold ZdLawsU.zs_cur. split; [exact CNI'|]. split; [exact AI'|]. split; [exact CNO'| exact AO']. }
    assert (R0 : rpres LBx sp0 (fun _ => False) m m').
    { apply (rpres_of_munch st LBx sp0 lo (fun _ => False) _ m m' HP MU WM); [| exact H_ATL| clear - SPB; lia].
      constructor; [| constructor; [| constructor]]; cbn [fst snd]; right; clear - SPB; lia. }
    assert (R : rpres LB sp0 (fun _ => False) m m') by (eapply rpres_weaken; [exact R0| apply Z.le_refl| exact H_SUB| tauto]).
    assert (OPRE' : rw_cells psegs m' dst [CB (length (c2_out x)) (to_bytes (c2_out x))]).
    { eapply rpres_rw_cells; [exact R| exact OPRE| | intros a _ []].
      eapply rclient_range_shrink; [exact c2_rdst|]. cbn [cells_size csize]. clear - ZO ZOL. unfold zlength in *. lia. }
    assert (OROOM' : rw_cells psegs m' (dst + zlength (c2_out x)) [CB (Z.to_nat (dl - zlength (c2_out x))) junk]).
    { eapply rpres_rw_cells; [exact R| exact OROOM| | intros a _ []].
      apply (rclient_range_sub _ _ _ _ _ _ c2_rdst); cbn [cells_size csize]; clear - ZO ZOL; lia. }
    assert (INB' : bytes_at psegs m' src (to_bytes inb)).
    { eapply rpres_bytes_at; [exact R| exact INB| | intros a _ []].
      unfold to_bytes. rewrite length_map. replace src with (src - 1 + 1) at 1 by ring.
      apply (rclient_range_sub _ _ _ _ _ _ H_RSRC); [apply Z.le_0_1| apply Nat2Z.is_nonneg|].
      unfold zlength. rewrite Z.add_comm. apply Z.le_refl. }
    assert (DLC' : rw_cells psegs m' dlc [C8 (Z_to_bv 64 0)]) by (eapply rpres_rw_cells; [exact R| exact DLC| exact H_RDLC| intros a _ []]).
    assert (FRR' : rw_cells psegs m' (SP + 112) [CB 48 frb]).
    { eapply rw_cells_transport; [exact FRR| exact MU| exact WM|]. cbn [disjoint_from cells_size csize].
      repeat split; clear - SPB; lia. }
    assert (WRS' : wr_at psegs m' SP 112).
    { destruct WRS as (W1 & W2 & W3). split; [exact W1|]. split; [exact W2|]. intros i Hi. apply WM. apply W3. exact Hi. }
    assert (HP' : RHEAP st LBx m').
    { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
      eapply Forall_impl; [| exact WF]. intros iv (_ & _ & P3 & _). exact P3. }
    assert (AUX' : rauxv_ok m' ab).
    { eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
      eapply Forall_impl; [| exact WF]. intros [l h] (P1 & P2 & _ & _). cbn [fst snd] in *. unfold RAUXV_CELL.
      split; [exact P2| clear - P1; lia]. }
    assert (UR' : ArmStmtP.prelro_cells0 m') by exact (urelro_frame_out m m' _ UR MU WOUT).
    assert (AEF' : aef_cells psegs PAEF_BLOCK PAEF_EXT m' d) by exact (aef_cells_frame_out m m' _ d AEF MU WM WOUT).
    assert (ERR' : rw_cells psegs m' RERRNO [C4 errv]).
    { eapply rw_cells_img_frame; [exact ERR| exact MU| exact WM| exact WOUT| unfold RERRNO; lia| unfold RERRNO; cbn; lia]. }
    assert (PR' : rpres LB sp0 (ZcStmtDU.zcX dst dl dlc 0) m0 m').
    { eapply rpres_trans; [exact PR|]. eapply rpres_weaken; [exact R| apply Z.le_refl| intros b Hb; exact Hb| intros a []]. }
    unfold c2_mem. split; [exact SR'|].
    split; [unfold zs_cursors; split; [exact CNI'|]; split; [exact AI'|]; split; [exact CNO'| exact AO']|].
    split; [exact OPRE'|]. split; [exists junk; exact OROOM'|].
    split; [exact MI'|]. split; [exact ST'|]. split; [exact UR'|]. split; [exact INB'|]. split; [exact FRR'|].
    split; [exact WRS'|]. split; [exact DLC'|]. split; [exact HP'|]. split; [exact AEF'|]. split; [exact ERR'|].
    split; [exact AUX'| split; [exact PR'| exact HD]].
  Qed.

  (** E7.0c's input clause at a pass's call: from the byte below next_in to the source's end, the bytes are the
      caller's, so apart from the stream and its blocks *)
  Lemma c2_in_apart : forall (m : mem) (ids : list N) a, RHEAP st LBx m -> src - 1 <= a < src + zlength inb ->
    ~ fp_strm SP a /\ ~ fp_blks L ids a.
  Proof.
    intros m ids a HP Ha.
    pose proof (@ATOP_lo rc) as AL.
    assert (SPB : AddrU.img_hi < ATOP /\ ATOP <= lo /\ lo + 16384 <= SP /\ SP + 160 = sp0).
    { pose proof H_LO as X. unfold ZD_STACK_U in X. clear - AL X H_ATL H_SP. lia. }
    pose proof H_RSRC as RS. split.
    - unfold fp_strm. intros HS.
      match type of HS with _ <= _ < _ + ?c => assert (E112 : c = 112) by reflexivity; rewrite E112 in HS end.
      destruct RS as [X|[(X1 & X2 & _)|(b & Hb & X1 & X2)]].
      + clear - X Ha HS SPB. lia.
      + clear - X1 X2 Ha HS SPB. lia.
      + pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HP (H_SUB b Hb)) as (_ & _ & _ & R4 & _).
        clear - X1 X2 Ha HS R4 SPB. lia.
    - intros (b & blk & _ & Hb & Hr). destruct (H_BLK b blk Hb) as [IX NIN].
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blk HP IX) as (_ & _ & _ & R4 & R5).
      destruct RS as [X|[(X1 & X2 & _)|(b' & Hb' & X1 & X2)]].
      + clear - X Ha Hr R4 SPB. lia.
      + clear - X1 X2 Ha Hr R5. lia.
      + assert (NE : blk_id b' <> blk_id blk).
        { intros E. apply NIN.
          rewrite <- (nodup_map_eq blk_id LBx b' blk (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) (H_SUB b' Hb') IX E).
          exact Hb'. }
        pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP (H_SUB b' Hb') IX NE) as DJ.
        clear - X1 X2 Ha Hr DJ. lia.
  Qed.

  (** ** One deflate call of the loop: from deflate's entry (the pass's refills done: the cursors hold [c2_ai] /
      [c2_ao], a1 the flush) to its return, with the next pass boundary's facts for [compress2_body inb x] *)
  Lemma c2_call : forall (Q : machine_state -> Prop) (x : c2st) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    c2_book x -> c2_mem x (c2_ai x) (c2_ao x) m -> ZArmsD.dslp_window_bad (c2_s x) = false ->
    bv_unsigned ra mod 2 = 0 -> frm0 fc ->
    (forall (m' : mem) (fc' : bv 32) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       c2_book (compress2_body inb x) ->
       c2_mem (compress2_body inb x) (c2_avail_in (compress2_body inb x)) (c2_avail_out (compress2_body inb x)) m' ->
       frm0 fc' -> -2^31 <= c2_err (compress2_body inb x) < 2^31 ->
       evt psegs Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (c2_err (compress2_body inb x)))
                            a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                       F (ret_pc ra) fc' None m' (seg_rom psegs))) ->
    evt psegs Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 SP) (Z_to_bv 64 (c2_fl x)) a2 a3 a4 a5 a6 a7
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 U_DEFLATE) fc None m (seg_rom psegs)).
  Proof.
    intros Q x m F fc ra gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 BK MM WB RAE FRM K.
    pose proof (@ATOP_lo rc) as AL.
    destruct (c2_refill x BK) as (RI & RO & RLF & RSL & RFL & AI0 & AO0).
    pose proof BK as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10).
    destruct MM as (SR & CUR & OPRE & (junk & OROOM) & MI & ST & UR & INB & FRR & WRS & DLC & HP & AEF & ERR & AUX & PR & HD).
    pose proof (srep_zc_nohdr _ _ _ _ _ _ SR HD) as (G0 & N1 & N2 & N3 & N4).
    assert (SPB : AddrU.img_hi < ATOP /\ ATOP <= lo /\ lo + 16384 <= SP /\ SP + 160 = sp0 /\ sp0 <= ab /\ ab <= 2^47).
    { pose proof H_LO as X. unfold ZD_STACK_U in X. clear - AL X H_ATL H_SP H_AB H_AB47. lia. }
    assert (SPU : bv_unsigned (Z_to_bv 64 SP) = SP) by (apply unsigned_lit; clear - SPB; lia).
    assert (ZO : 0 <= zlength (c2_out x)) by (clear - x; unfold zlength; lia).
    assert (ZOL : zlength (c2_out x) <= dl) by (clear - B5 B6 B7; lia).
    set (cin := zfirstn (c2_ai x) (zskipn (c2_in_pos x) inb)).
    assert (LCIN : zlength cin = c2_ai x).
    { subst cin. clear - RI B1 B4 AI0. unfold zfirstn, zskipn, zlength in *. rewrite length_firstn, length_skipn. lia. }
    assert (CINB : cin = zskipn (c2_in_pos x) inb).
    { subst cin. unfold zfirstn, zskipn. apply firstn_all2. rewrite length_skipn. clear - RI B1 B4 AI0. unfold zlength in *. lia. }
    assert (BIN : bytes_at psegs m (src + c2_in_pos x) (to_bytes cin)).
    { rewrite CINB. unfold zskipn, to_bytes. pose proof INB as X. unfold to_bytes in X.
      rewrite <- (firstn_skipn (Z.to_nat (c2_in_pos x)) inb), map_app in X.
      apply (proj1 (bytes_at_app _ _ _ _ _)) in X. destruct X as [_ X].
      rewrite length_map, length_firstn in X.
      replace (src + c2_in_pos x) with (src + Z.of_nat (Nat.min (Z.to_nat (c2_in_pos x)) (length inb))); [exact X|].
      clear - B1 B4 RI AI0. unfold zlength in *. lia. }
    assert (CBY : Forall (fun b => 0 <= b < 256) cin).
    { rewrite CINB. unfold zskipn. apply Forall_skipn_c2. exact H_INB. }
    assert (CLEN : zlength cin < 2^31) by (rewrite LCIN; clear - RI B1 AI0 H_INL; lia).
    assert (LBlo : forall b, In b LB -> blk_addr b + blk_size b <= ATOP).
    { intros b Hb. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HP (H_SUB b Hb)) as (_ & _ & _ & R & _). exact R. }
    assert (ODST : sp0 <= dst - 1 \/ dst + dl <= ATOP).
    { pose proof H_RDST as RD. destruct RD as [X|[(X1 & X2 & _)|(b & Hb & X1 & X2)]].
      - left. exact X.
      - right. clear - X2 SPB. lia.
      - right. pose proof (LBlo b Hb) as Y. clear - X2 Y. lia. }
    (* ---- the deflate call's premises ---- *)
    assert (ZPRE : zd_pre m lo (Z_to_bv 64 SP) ra fc).
    { unfold zd_pre. rewrite SPU. split; [exact MI|]. split; [exact ST|]. split; [exact H_LO|]. split; [exact H_AL|].
      split; [exact RAE| exact FRM]. }
    assert (SAP : stk_apart L SP (c2_s x) lo (Z_to_bv 64 SP)).
    { unfold stk_apart, strm_ivls. rewrite SPU. constructor; [cbn [fst snd]; left; apply Z.le_ge, Z.le_refl|].
      apply Forall_blk_ivls. intros b blk _ Hb. cbn [fst snd]. right.
      destruct (H_BLK b blk Hb) as [IX _].
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blk HP IX) as (_ & _ & _ & R4 & _). clear - R4 SPB. lia. }
    assert (PVIMG : SP + 112 <= AddrU.img_lo \/ AddrU.img_hi <= SP) by (right; clear - SPB; lia).
    assert (CUR' : zs_cursors m SP (src + c2_in_pos x) (zlength cin) (dst + zlength (c2_out x)) (c2_ao x))
      by (rewrite LCIN; exact CUR).
    assert (OROOM' : rw_cells psegs m (dst + zlength (c2_out x)) [CB (Z.to_nat (c2_ao x)) junk]) by (rewrite RO; exact OROOM).
    assert (OCAP : 0 <= c2_ao x < 2^31) by (rewrite RO; clear - ZO ZOL H_DL; lia).
    assert (OIMG : dst + zlength (c2_out x) + c2_ao x <= AddrU.img_lo \/ AddrU.img_hi <= dst + zlength (c2_out x))
      by (rewrite RO; clear - ZO H_DSTIMG; lia).
    assert (OPOS : 0 < dst + zlength (c2_out x)) by (clear - ZO H_DST; lia).
    assert (OSTK : bv_unsigned (Z_to_bv 64 SP) <= dst + zlength (c2_out x) \/ dst + zlength (c2_out x) + c2_ao x <= lo)
      by (rewrite SPU, RO; clear - ZO ODST SPB; lia).
    assert (FLR : Z_NO_FLUSH <= c2_fl x <= Z_TREES) by (rewrite RFL; cbv; split; discriminate).
    (* E7.0: the guard's no, from the window *)
    assert (GRD : ZArmsD.dslp_deflate_bad (hd_lookup (zt_heads DslZlib.zt_init) (ds_gzhead (c2_s x))) (c2_s x) (zlength cin)
                    (c2_ao x) (c2_fl x) = false) by (unfold ZArmsD.dslp_deflate_bad; rewrite WB; reflexivity).
    (* E7.0b / c: the input buffer, from the byte below it *)
    assert (IPOS : 0 < src + c2_in_pos x) by (clear - H_SRC B1; lia).
    assert (ISTK : bv_unsigned (Z_to_bv 64 SP) <= src + c2_in_pos x \/ src + c2_in_pos x + zlength cin <= lo).
    { rewrite SPU, LCIN. pose proof H_RSRC as RS. destruct RS as [X|[(X1 & X2 & _)|(b & Hb & X1 & X2)]].
      - left. clear - X SPB B1. lia.
      - right. clear - X2 SPB RI B1. lia.
      - right. pose proof (LBlo b Hb) as Y. clear - X2 Y SPB RI B1. lia. }
    assert (IAP : forall a, src + c2_in_pos x - 1 <= a < src + c2_in_pos x + zlength cin ->
              ~ fp_strm SP a /\ ~ fp_blks L (def_blks (c2_s x)) a).
    { intros a Ha. rewrite LCIN in Ha. apply (c2_in_apart m (def_blks (c2_s x)) a HP). clear - Ha RI B1. lia. }
    assert (B63 : bv_unsigned (Z_to_bv 64 SP) <= 2^63 /\ SP + ZSTRM_SIZE <= 2^63 /\ src + c2_in_pos x + zlength cin < 2^63
                  /\ dst + zlength (c2_out x) + c2_ao x <= 2^63).
    { rewrite SPU, LCIN, RO. unfold ZSTRM_SIZE. clear - SPB RI B1 H_SRCAB H_DSTAB ZO. lia. }
    destruct B63 as (B631 & B632 & B633 & B634).
    (* E7.0e: the output from the byte below it *)
    assert (OAP : forall a, dst + zlength (c2_out x) - 1 <= a < dst + zlength (c2_out x) + c2_ao x ->
              ~ fp_strm SP a /\ ~ fp_blks L (def_blks (c2_s x)) a /\ ~ (src + c2_in_pos x - 1 <= a < src + c2_in_pos x + zlength cin)).
    { intros a Ha. rewrite RO in Ha. rewrite LCIN.
      assert (Hd : dst - 1 <= a < dst + dl) by (clear - Ha ZO; lia).
      split; [| split].
      - unfold fp_strm. intros HS.
        match type of HS with _ <= _ < _ + ?c => assert (E112 : c = 112) by reflexivity; rewrite E112 in HS end.
        clear - HS Hd ODST SPB. lia.
      - intros (b & blk & _ & Hb & Hr). destruct (H_BLK b blk Hb) as [IX NIN].
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blk HP IX) as (_ & _ & _ & R4 & R5).
        pose proof H_RDST as RD. destruct RD as [X|[(X1 & X2 & _)|(b' & Hb' & X1 & X2)]].
        + clear - X Hd Hr R4 SPB. lia.
        + clear - X1 X2 Hd Hr R5. lia.
        + assert (NE : blk_id b' <> blk_id blk).
          { intros E. apply NIN.
            rewrite <- (nodup_map_eq blk_id LBx b' blk (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) (H_SUB b' Hb') IX E).
            exact Hb'. }
          pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP (H_SUB b' Hb') IX NE) as DJ.
          clear - X1 X2 Hd Hr DJ. lia.
      - clear - Hd H_AP1 RI B1 AI0. lia. }
    (* ---- the model's pass: the call is deflate_m (gzhead 0), then the update ---- *)
    destruct (deflate_m (c2_s x) (mkZCall cin (c2_ao x) (c2_z x)) (c2_fl x)) as [s' r] eqn:EDM.
    assert (EY : compress2_body inb x = mkC2 s' (zr_strm r) (c2_lf x) (c2_sl x) (c2_in_pos x + zr_consumed r)
                   (c2_ai x - zr_consumed r) (c2_ao x - zlength (zr_output r)) (List.rev_append (zr_output r) (c2_out_rev x))
                   (zr_rc r)).
    { rewrite c2_body_eq. unfold c2_zc. change (zfirstn (c2_ai x) (zskipn (c2_in_pos x) inb)) with cin. rewrite EDM.
      reflexivity. }
    rewrite EY in K.
    (* E7.0f: HDRP at the stream's record (gzhead 0); the NUL / extra_len premise is vacuous; r12b's trep frame premise
       is True here (the zc stream's trep is [fun _ _ _ _ => True]) *)
    assert (HD1 : DeflateHdrpDef.HDRP (hd_lookup (zt_heads DslZlib.zt_init) (ds_gzhead (c2_s x))) (c2_s x)) by (rewrite G0; exact HD).
    eapply evt_cut.
    { exact (DEF L (fun _ => None) [] DslZlib.zt_init m F fc ra (Z_to_bv 64 SP) gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo SP (c2_fl x) (src + c2_in_pos x) (dst + zlength (c2_out x))
                 (c2_ao x) cin (c2_z x) (c2_s x) junk (conj SR G0) I ZPRE SAP UR H_ATL PVIMG CUR' BIN CBY CLEN OROOM' OCAP OIMG OPOS OSTK
                 FLR GRD IPOS ISTK IAP OAP B631 B632 B633 B634 HD1 (fun NZ => False_ind _ (NZ G0)) (fun _ _ => I)). }
    cbv beta. intros ms1 POST.
    rewrite (ZcModel.deflate_gm_null _ _ _ _ G0 N1 N2 N3 N4), EDM in POST. cbv beta iota in POST. unfold zd_ret in POST.
    destruct POST as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc' & m' & -> & FRM' & RC
                      & MU & WM & MI' & ST' & (SR' & _) & CUR2 & (junk' & OUT2) & CONS & OLEN & OBY & HDP).
    rewrite G0 in HDP.
    rewrite SPU in ST', MU.
    (* ---- the frame: the call's footprint ---- *)
    pose proof (c2_win m (def_blks (c2_s x)) (zlength (c2_out x)) (c2_ao x) HP ZO RO ZOL) as WALL.
    assert (MU0 : munch ((SP, SP + ZSTRM_SIZE) :: blk_ivls L (def_blks (c2_s x))
                         ++ [(dst + zlength (c2_out x), dst + zlength (c2_out x) + c2_ao x)] ++ [(lo, SP)]) m m').
    { unfold strm_ivls in MU. rewrite <- app_assoc in MU. exact MU. }
    set (W0 := (SP, SP + ZSTRM_SIZE) :: blk_ivls L (def_blks (c2_s x))
                 ++ [(dst + zlength (c2_out x), dst + zlength (c2_out x) + c2_ao x)] ++ [(lo, SP)]) in *.
    assert (WOUT : wout W0) by (eapply Forall_impl; [| exact WALL]; intros iv (P1 & _); exact P1).
    assert (HP' : RHEAP st LBx m').
    { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU0| exact WM|].
      eapply Forall_impl; [| exact WALL]. intros iv (_ & _ & P3 & _). exact P3. }
    assert (AUX' : rauxv_ok m' ab).
    { eapply rauxv_ok_frame; [exact AUX| exact MU0| exact WM|].
      eapply Forall_impl; [| exact WALL]. intros [l h] (P1 & P2 & _ & _). cbn [fst snd] in *. unfold RAUXV_CELL.
      split; [exact P2| clear - P1; lia]. }
    assert (FRR' : rw_cells psegs m' (SP + 112) [CB 48 frb]).
    { eapply rw_cells_transport; [exact FRR| exact MU0| exact WM|]. apply Forall_disjoint.
      eapply Forall_impl; [| exact WALL]. intros [l h] (_ & _ & _ & P4). cbn [fst snd cells_size csize] in *. clear - P4. lia. }
    assert (UR' : ArmStmtP.prelro_cells0 m') by exact (urelro_frame_out m m' W0 UR MU0 WOUT).
    assert (AEF' : aef_cells psegs PAEF_BLOCK PAEF_EXT m' d) by exact (aef_cells_frame_out m m' W0 d AEF MU0 WM WOUT).
    assert (ERR' : rw_cells psegs m' RERRNO [C4 errv]).
    { eapply rw_cells_img_frame; [exact ERR| exact MU0| exact WM| exact WOUT| unfold RERRNO; lia| unfold RERRNO; cbn; lia]. }
    assert (WRS' : wr_at psegs m' SP 112).
    { destruct WRS as (W1 & W2 & W3). split; [exact W1|]. split; [exact W2|]. intros i Hi. apply WM. apply W3. exact Hi. }
    (* ---- the caller's bytes outside the output window ---- *)
    set (XO := fun a => dst + zlength (c2_out x) <= a < dst + dl).
    assert (R1 : rpres LB sp0 XO m m').
    { eapply (rpres_of_strm_munch st LB LBx L (def_blks (c2_s x)) m m' lo SP sp0 (dst + zlength (c2_out x)) (c2_ao x) XO HP H_SUB);
        [intros b blk _ Hb; exact (H_BLK b blk Hb)| clear - SPB; lia| exact H_ATL| clear - SPB; lia| | exact MU0| exact WM].
      intros a Ha. unfold XO. rewrite RO in Ha. clear - Ha. lia. }
    assert (OPRE' : rw_cells psegs m' dst [CB (length (c2_out x)) (to_bytes (c2_out x))]).
    { eapply rpres_rw_cells; [exact R1| exact OPRE| |].
      - eapply rclient_range_shrink; [exact c2_rdst|]. cbn [cells_size csize]. clear - ZO ZOL. unfold zlength in *. lia.
      - intros a Ha. unfold XO. cbn [cells_size csize] in Ha. clear - Ha. unfold zlength. lia. }
    assert (INB' : bytes_at psegs m' src (to_bytes inb)).
    { eapply rpres_bytes_at; [exact R1| exact INB| |].
      - unfold to_bytes. rewrite length_map. replace src with (src - 1 + 1) at 1 by ring.
        apply (rclient_range_sub _ _ _ _ _ _ H_RSRC); [apply Z.le_0_1| apply Nat2Z.is_nonneg|].
        unfold zlength. rewrite Z.add_comm. apply Z.le_refl.
      - intros a Ha. unfold XO. unfold to_bytes in Ha. rewrite length_map in Ha. clear - Ha H_AP1 ZO. unfold zlength in *. lia. }
    assert (DLC' : rw_cells psegs m' dlc [C8 (Z_to_bv 64 0)]).
    { eapply rpres_rw_cells; [exact R1| exact DLC| exact H_RDLC|].
      intros a Ha. unfold XO. cbn [cells_size csize] in Ha. clear - Ha H_AP2 ZO. lia. }
    assert (PR' : rpres LB sp0 (ZcStmtDU.zcX dst dl dlc 0) m0 m').
    { eapply rpres_trans; [exact PR|]. eapply rpres_weaken; [exact R1| apply Z.le_refl| intros b Hb; exact Hb|].
      intros a Xa. unfold XO in Xa. unfold ZcStmtDU.zcX. left. clear - Xa ZO. lia. }
    (* ---- the output: the old bytes, then the call's ---- *)
    apply (proj1 (Malloc_ifaceP.rw_cells_app psegs m' _ [_] [_])) in OUT2. destruct OUT2 as [O1 O2].
    cbn [cells_size csize] in O2.
    assert (OC : rw_cells psegs m' dst [CB (length (c2_out x ++ zr_output r)) (to_bytes (c2_out x ++ zr_output r))]).
    { assert (OC2 : rw_cells psegs m' dst ([CB (length (c2_out x)) (to_bytes (c2_out x))]
                                            ++ [CB (length (zr_output r)) (to_bytes (zr_output r))])).
      { apply (proj2 (Malloc_ifaceP.rw_cells_app psegs m' dst _ _)). split; [exact OPRE'|]. cbn [cells_size csize].
        replace (dst + Z.of_nat (length (c2_out x) + 0)) with (dst + zlength (c2_out x)) by (unfold zlength; rewrite Nat.add_0_r; ring).
        exact O1. }
      pose proof (rw_cells_merge psegs m' dst [] [CB (length (c2_out x)) (to_bytes (c2_out x));
                                                  CB (length (zr_output r)) (to_bytes (zr_output r))] [] OC2) as OM.
      cbn [app cells_size cells_bytes csize cbytes] in OM. rewrite Nat.add_0_r, app_nil_r in OM.
      unfold to_bytes in OM |- *. rewrite length_app, map_app. exact OM. }
    (* ---- the next pass boundary ---- *)
    refine (K m' fc' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' _ _ FRM' _).
    - unfold c2_book. rewrite c2_out_step. cbn [c2_in_pos c2_avail_in c2_sourceLen c2_avail_out c2_left].
      rewrite RLF, RSL, zlength_app_Z. rewrite LCIN in CONS.
      refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))).
      all: try (clear - B1 CONS RI RO OLEN ZO; lia).
      apply Forall_app. split; [exact B10| exact OBY].
    - unfold c2_mem. rewrite c2_out_step. cbn [c2_s c2_z c2_in_pos c2_avail_in c2_avail_out].
      rewrite zlength_app_Z.
      split; [exact SR'|].
      split; [rewrite LCIN in CUR2; rewrite !Z.add_assoc; exact CUR2|].
      split; [exact OC|].
      split.
      { exists junk'. rewrite RO in O2.
        replace (dst + (zlength (c2_out x) + zlength (zr_output r)))
          with (dst + zlength (c2_out x) + Z.of_nat (length (zr_output r) + 0)) by (unfold zlength; rewrite Nat.add_0_r; ring).
        replace (dl - (zlength (c2_out x) + zlength (zr_output r))) with (dl - zlength (c2_out x) - zlength (zr_output r)) by ring.
        exact O2. }
      do 11 (split; [eassumption|]). split; [exact PR'| exact HDP].
    - exact RC.
  Qed.

  (** what follows a pass: the loop head for the next state on Z_OK, the exit (+0xf4, a0 = the code) otherwise *)
  Definition c2_K (Q : machine_state -> Prop) (y : c2st) (F : bvmap 5 word) (gp tp s5 s6 s7 s8 s9 s10 s11 : word) : Prop :=
    forall (m' : mem) (fc' : bv 32) (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      c2_book y -> c2_mem y (c2_avail_in y) (c2_avail_out y) m' -> frm0 fc' -> -2^31 <= c2_err y < 2^31 ->
      (c2_err y = Z_OK ->
       evt psegs Q (MS (mkR ra' (Z_to_bv 64 SP) gp tp t0' t1' t2' (Z_to_bv 64 dlc) (Z_to_bv 64 dst)
                            a0' a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 (c2_sourceLen y)) (Z_to_bv 64 (c2_left y)) (Z_to_bv 64 C2_MAX)
                            s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                       F (Z_to_bv 64 (addr! (AddrU.f_compress2_z + 0x108))) fc' None m' (seg_rom psegs)))
      /\ (c2_err y <> Z_OK ->
          evt psegs Q (MS (mkR ra' (Z_to_bv 64 SP) gp tp t0' t1' t2' (Z_to_bv 64 dlc) (Z_to_bv 64 dst)
                               (Z_to_bv 64 (c2_err y)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 (c2_sourceLen y))
                               (Z_to_bv 64 (c2_left y)) (Z_to_bv 64 C2_MAX) s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                          F (Z_to_bv 64 (addr! (AddrU.f_compress2_z + 0x114))) fc' None m' (seg_rom psegs))).

  (** call site 1 (+0x8c: seqz a1,s1 ; slli ; mv a0,sp ; jal deflate), the refills done, then +0x9c's branch *)
  Lemma c2_site1 : forall (Q : machine_state -> Prop) (x : c2st) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    c2_book x -> c2_mem x (c2_ai x) (c2_ao x) m -> ZArmsD.dslp_window_bad (c2_s x) = false -> frm0 fc -> c2_K Q (compress2_body inb x) F gp tp s5 s6 s7 s8 s9 s10 s11 ->
    evt psegs Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 dst) a0 a1 a2 a3 a4 a5 a6 a7
                         (Z_to_bv 64 (c2_sl x)) (Z_to_bv 64 (c2_lf x)) (Z_to_bv 64 C2_MAX) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrU.f_compress2_z + 0xac))) fc None m (seg_rom psegs)).
  Proof.
    intros Q x m F fc ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 BK MM WB FRM KS.
    destruct (c2_refill x BK) as (_ & _ & ELF & ESL & EFL & _).
    pose proof (c2_y_regs inb x) as (YL & YS). rewrite ELF in YL. rewrite ESL in YS.
    rewrite ESL, ELF. pose proof MM as (_ & _ & _ & _ & MI & _).
    (* seqz a1,s1 ; slli a1,a1,2 ; mv a0,sp ; jal deflate *)
    zstep. zstep. zstep. zstep.
    replace (Z.b2z (0 <? 1) ≪ 2) with (c2_fl x) by (rewrite EFL; reflexivity).
    refine (c2_call Q x m F fc (Z_to_bv 64 (symaddr ((AddrU.f_compress2_z + 0xbc)%Z))) gp tp t0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 dst) a2 a3 a4 a5 a6 a7
              (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 C2_MAX) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 BK MM WB _ FRM _).
    { rewrite unsigned_lit by lia. reflexivity. }
    intros m' fc' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' BK' MM' FRM' RC.
    set (y := compress2_body inb x) in *.
    destruct (KS m' fc' (Z_to_bv 64 (symaddr ((AddrU.f_compress2_z + 0xbc)%Z))) t0' t1' t2' (Z_to_bv 64 (c2_err y)) a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
                 BK' MM' FRM' RC) as [KOK KEX].
    rewrite YL, YS in KOK, KEX.
    pose proof MM' as (_ & _ & _ & _ & MI' & _).
    (* +0x9c: beqz a0, +0xe8 ; +0xa0: j +0xf4 *)
    ret_pc_lits. zstep.
    rewrite (bv_eqb_lit0 (c2_err y)) by lia.
    destruct (Z.eqb_spec (c2_err y) 0) as [E|E].
    - cbv beta iota. exact (KOK E).
    - zstep. exact (KEX E).
  Qed.

  (** call site 2 (+0xd4: seqz a1,s1 ; slli ; mv a0,sp ; jal deflate, after the input refill), then +0xe4's branch *)
  Lemma c2_site2 : forall (Q : machine_state -> Prop) (x : c2st) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    c2_book x -> c2_mem x (c2_ai x) (c2_ao x) m -> ZArmsD.dslp_window_bad (c2_s x) = false -> frm0 fc -> c2_K Q (compress2_body inb x) F gp tp s5 s6 s7 s8 s9 s10 s11 ->
    evt psegs Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 dst) a0 a1 a2 a3 a4 a5 a6 a7
                         (Z_to_bv 64 (c2_sl x)) (Z_to_bv 64 (c2_lf x)) (Z_to_bv 64 C2_MAX) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrU.f_compress2_z + 0xf4))) fc None m (seg_rom psegs)).
  Proof.
    intros Q x m F fc ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 BK MM WB FRM KS.
    destruct (c2_refill x BK) as (_ & _ & ELF & ESL & EFL & _).
    pose proof (c2_y_regs inb x) as (YL & YS). rewrite ELF in YL. rewrite ESL in YS.
    rewrite ESL, ELF. pose proof MM as (_ & _ & _ & _ & MI & _).
    (* seqz a1,s1 ; slli a1,a1,2 ; mv a0,sp ; jal deflate *)
    zstep. zstep. zstep. zstep.
    replace (Z.b2z (0 <? 1) ≪ 2) with (c2_fl x) by (rewrite EFL; reflexivity).
    refine (c2_call Q x m F fc (Z_to_bv 64 (symaddr ((AddrU.f_compress2_z + 0x104)%Z))) gp tp t0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 dst) a2 a3 a4 a5 a6 a7
              (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 C2_MAX) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 BK MM WB _ FRM _).
    { rewrite unsigned_lit by lia. reflexivity. }
    intros m' fc' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' BK' MM' FRM' RC.
    set (y := compress2_body inb x) in *.
    destruct (KS m' fc' (Z_to_bv 64 (symaddr ((AddrU.f_compress2_z + 0x104)%Z))) t0' t1' t2' (Z_to_bv 64 (c2_err y)) a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
                 BK' MM' FRM' RC) as [KOK KEX].
    rewrite YL, YS in KOK, KEX.
    pose proof MM' as (_ & _ & _ & _ & MI' & _).
    (* +0xe4: bnez a0, +0xf4 *)
    ret_pc_lits. zstep.
    rewrite (bv_eqb_lit0 (c2_err y)) by lia.
    destruct (Z.eqb_spec (c2_err y) 0) as [E|E].
    - cbv beta iota. exact (KOK E).
    - cbv beta iota. exact (KEX E).
  Qed.

  (** the input refill (+0xc0: avail_in = min(sourceLen, MAX) ; sourceLen -= it), then call site 2 *)
  Lemma c2_rin : forall (Q : machine_state -> Prop) (x : c2st) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    c2_book x -> c2_mem x (c2_avail_in x) (c2_ao x) m -> ZArmsD.dslp_window_bad (c2_s x) = false -> frm0 fc -> c2_avail_in x = 0 ->
    c2_K Q (compress2_body inb x) F gp tp s5 s6 s7 s8 s9 s10 s11 ->
    evt psegs Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 dst) a0 a1 a2 a3 a4 a5 a6 a7
                         (Z_to_bv 64 (c2_sourceLen x)) (Z_to_bv 64 (c2_lf x)) (Z_to_bv 64 C2_MAX) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrU.f_compress2_z + 0xe0))) fc None m (seg_rom psegs)).
  Proof.
    intros Q x m F fc ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 BK MM WB FRM AI0 KS.
    pose proof BK as (B1 & B2 & B3 & B4 & _).
    destruct (c2_refill x BK) as (_ & _ & _ & ESL & _).
    assert (SLR : 0 <= c2_sourceLen x <= C2_MAX) by (pose proof H_INL; unfold C2_MAX; lia).
    assert (EAI : c2_ai x = c2_sourceLen x).
    { unfold c2_ai. rewrite AI0. change (0 =? 0) with true. cbv iota.
      destruct (C2_MAX <? c2_sourceLen x) eqn:LT; [apply Z.ltb_lt in LT; lia| reflexivity]. }
    pose proof MM as (_ & (CNI & CAI & CNO & CAO) & _ & _ & MI & ST & _).
    pose proof (munch_refl [(SP + 8, SP + 12); (SP + 32, SP + 36)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* mv a0,s1 ; bltu s1,s2,+0xcc *)
    zstep. zstep.
    rewrite (bv_ltu_lits (c2_sourceLen x) C2_MAX) by (unfold C2_MAX in *; lia).
    destruct (Z.ltb_spec (c2_sourceLen x) C2_MAX) as [LT|GE].
    - (* sw a0,8(sp) ; sub s1,s1,a0 *)
      cbv beta iota. zstep. zstep.
      replace (c2_sourceLen x + - c2_sourceLen x) with (c2_sl x) by (rewrite ESL; ring).
      rewrite <- EAI in CAI.
      pose proof (c2_mem_refill x _ _ (c2_ai x) (c2_ao x) m _ BK MM MU WM MI ST CAI CAO) as MM1.
      exact (c2_site2 Q x _ F fc ra gp tp t0 t1 t2 (Z_to_bv 64 (c2_sourceLen x)) a1 a2 a3 a4 a5 a6 a7
                      s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 BK MM1 WB FRM KS).
    - (* sl = MAX: mv a0,s2 ; sw ; sub *)
      assert (E : c2_sourceLen x = C2_MAX) by lia.
      cbv beta iota. zstep. zstep. zstep.
      replace (c2_sourceLen x + - C2_MAX) with (c2_sl x) by (rewrite ESL, E; ring).
      rewrite <- E, <- EAI in CAI.
      pose proof (c2_mem_refill x _ _ (c2_ai x) (c2_ao x) m _ BK MM MU WM MI ST CAI CAO) as MM1.
      exact (c2_site2 Q x _ F fc ra gp tp t0 t1 t2 (Z_to_bv 64 C2_MAX) a1 a2 a3 a4 a5 a6 a7
                      s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 BK MM1 WB FRM KS).
  Qed.

  (** the model's refill values when a cursor is non-zero / when the output cursor is empty *)
  Lemma c2_ao_nz : forall x, c2_avail_out x <> 0 -> c2_ao x = c2_avail_out x /\ c2_lf x = c2_left x.
  Proof. intros x H. unfold c2_ao, c2_lf. apply Z.eqb_neq in H. rewrite H. split; reflexivity. Qed.

  Lemma c2_ai_nz : forall x, c2_avail_in x <> 0 -> c2_ai x = c2_avail_in x /\ c2_sl x = c2_sourceLen x.
  Proof. intros x H. unfold c2_ai, c2_sl. apply Z.eqb_neq in H. rewrite H. split; reflexivity. Qed.

  Lemma c2_ao_z : forall x, c2_book x -> c2_avail_out x = 0 -> c2_ao x = c2_left x /\ c2_lf x = 0.
  Proof.
    intros x (_ & _ & _ & _ & B5 & B6 & B7 & _) H.
    assert (ZO : 0 <= zlength (c2_out x)) by (clear; unfold zlength; lia).
    unfold c2_lf, c2_ao. rewrite H. change (0 =? 0) with true. cbv iota.
    destruct (C2_MAX <? c2_left x) eqn:LT; [apply Z.ltb_lt in LT; pose proof H_DL; unfold C2_MAX in LT; lia|].
    split; [reflexivity| ring].
  Qed.

  (** the output refill (+0xa4: avail_out = min(left, MAX) ; left -= it), then +0xb8's check of avail_in: call site 1, or
      the input refill *)
  Lemma c2_rout : forall (Q : machine_state -> Prop) (x : c2st) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    c2_book x -> c2_mem x (c2_avail_in x) (c2_avail_out x) m -> ZArmsD.dslp_window_bad (c2_s x) = false -> frm0 fc -> c2_avail_out x = 0 ->
    c2_K Q (compress2_body inb x) F gp tp s5 s6 s7 s8 s9 s10 s11 ->
    evt psegs Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 dst) a0 a1 a2 a3 a4 a5 a6 a7
                         (Z_to_bv 64 (c2_sourceLen x)) (Z_to_bv 64 (c2_left x)) (Z_to_bv 64 C2_MAX) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrU.f_compress2_z + 0xc4))) fc None m (seg_rom psegs)).
  Proof.
    intros Q x m F fc ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 BK MM WB FRM AO0 KS.
    pose proof BK as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & _).
    destruct (c2_ao_z x BK AO0) as (EAO & ELF).
    assert (ZO : 0 <= zlength (c2_out x)) by (clear; unfold zlength; lia).
    assert (LR : 0 <= c2_left x <= C2_MAX) by (pose proof H_DL; unfold C2_MAX; lia).
    assert (AIR : 0 <= c2_avail_in x < 2^32) by (pose proof H_INL; lia).
    pose proof MM as (_ & (CNI & CAI & CNO & CAO) & _ & _ & MI & ST & _).
    pose proof (munch_refl [(SP + 8, SP + 12); (SP + 32, SP + 36)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* mv a0,s4 ; bltu s4,s2,+0xb0 *)
    zstep. zstep.
    rewrite (bv_ltu_lits (c2_left x) C2_MAX) by (unfold C2_MAX in *; lia).
    destruct (Z.ltb_spec (c2_left x) C2_MAX) as [LT|GE].
    - (* sw a0,32(sp) ; sub s4,s4,a0 ; lw a0,8(sp) ; bnez a0,+0x8c *)
      cbv beta iota. zstep. zstep.
      replace (c2_left x + - c2_left x) with (c2_lf x) by (rewrite ELF; ring).
      rewrite <- EAO in CAO.
      pose proof (c2_mem_refill x _ _ (c2_avail_in x) (c2_ao x) m _ BK MM MU WM MI ST CAI CAO) as MM1.
      zstep. zstep.
      rewrite (sx32_eqb0 (c2_avail_in x)) by exact AIR.
      destruct (Z.eqb_spec (c2_avail_in x) 0) as [AI0|AIN].
      + cbv beta iota.
        exact (c2_rin Q x _ F fc ra gp tp t0 t1 t2 (sx32 (Z_to_bv 64 (c2_avail_in x))) a1 a2 a3 a4 a5 a6 a7
                      s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 BK MM1 WB FRM AI0 KS).
      + cbv beta iota. destruct (c2_ai_nz x AIN) as (EAI & ESL'). rewrite <- EAI in MM1. rewrite <- ESL'.
        exact (c2_site1 Q x _ F fc ra gp tp t0 t1 t2 (sx32 (Z_to_bv 64 (c2_avail_in x))) a1 a2 a3 a4 a5 a6 a7
                        s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 BK MM1 WB FRM KS).
    - (* left = MAX: mv a0,s2 first *)
      assert (E : c2_left x = C2_MAX) by lia.
      cbv beta iota. zstep. zstep. zstep.
      replace (c2_left x + - C2_MAX) with (c2_lf x) by (rewrite ELF, E; ring).
      rewrite <- E, <- EAO in CAO.
      pose proof (c2_mem_refill x _ _ (c2_avail_in x) (c2_ao x) m _ BK MM MU WM MI ST CAI CAO) as MM1.
      zstep. zstep.
      rewrite (sx32_eqb0 (c2_avail_in x)) by exact AIR.
      destruct (Z.eqb_spec (c2_avail_in x) 0) as [AI0|AIN].
      + cbv beta iota.
        exact (c2_rin Q x _ F fc ra gp tp t0 t1 t2 (sx32 (Z_to_bv 64 (c2_avail_in x))) a1 a2 a3 a4 a5 a6 a7
                      s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 BK MM1 WB FRM AI0 KS).
      + cbv beta iota. destruct (c2_ai_nz x AIN) as (EAI & ESL'). rewrite <- EAI in MM1. rewrite <- ESL'.
        exact (c2_site1 Q x _ F fc ra gp tp t0 t1 t2 (sx32 (Z_to_bv 64 (c2_avail_in x))) a1 a2 a3 a4 a5 a6 a7
                        s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 BK MM1 WB FRM KS).
  Qed.

  (** one pass from the loop head (+0xe8: lw avail_out ; bnez ; +0x84: lw avail_in ; beqz): the refills the cursors need,
      then call site 1 or 2 *)
  Lemma c2_pass : forall (Q : machine_state -> Prop) (x : c2st) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    c2_book x -> c2_mem x (c2_avail_in x) (c2_avail_out x) m -> ZArmsD.dslp_window_bad (c2_s x) = false -> frm0 fc ->
    c2_K Q (compress2_body inb x) F gp tp s5 s6 s7 s8 s9 s10 s11 ->
    evt psegs Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 dst) a0 a1 a2 a3 a4 a5 a6 a7
                         (Z_to_bv 64 (c2_sourceLen x)) (Z_to_bv 64 (c2_left x)) (Z_to_bv 64 C2_MAX) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrU.f_compress2_z + 0x108))) fc None m (seg_rom psegs)).
  Proof.
    intros Q x m F fc ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 BK MM WB FRM KS.
    pose proof BK as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & _).
    assert (ZO : 0 <= zlength (c2_out x)) by (clear; unfold zlength; lia).
    assert (AOR : 0 <= c2_avail_out x < 2^32) by (pose proof H_DL; lia).
    assert (AIR : 0 <= c2_avail_in x < 2^32) by (pose proof H_INL; lia).
    pose proof MM as (_ & (CNI & CAI & CNO & CAO) & _ & _ & MI & ST & _).
    (* lw a0,32(sp) ; bnez a0,+0x84 *)
    zstep. zstep.
    rewrite (sx32_eqb0 (c2_avail_out x)) by exact AOR.
    destruct (Z.eqb_spec (c2_avail_out x) 0) as [AO0|AON].
    - (* +0xf0: j +0xa4 *)
      cbv beta iota delta [negb]. zstep.
      exact (c2_rout Q x m F fc ra gp tp t0 t1 t2 (sx32 (Z_to_bv 64 (c2_avail_out x))) a1 a2 a3 a4 a5 a6 a7
                     s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 BK MM WB FRM AO0 KS).
    - cbv beta iota delta [negb]. destruct (c2_ao_nz x AON) as (EAO & ELF).
      (* +0x84: lw a0,8(sp) ; beqz a0,+0xc0 *)
      zstep. zstep.
      rewrite (sx32_eqb0 (c2_avail_in x)) by exact AIR.
      destruct (Z.eqb_spec (c2_avail_in x) 0) as [AI0|AIN].
      + cbv beta iota. rewrite <- EAO in MM. rewrite <- ELF.
        exact (c2_rin Q x m F fc ra gp tp t0 t1 t2 (sx32 (Z_to_bv 64 (c2_avail_in x))) a1 a2 a3 a4 a5 a6 a7
                      s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 BK MM WB FRM AI0 KS).
      + cbv beta iota. destruct (c2_ai_nz x AIN) as (EAI & ESL).
        rewrite <- EAO, <- EAI in MM. rewrite <- ELF, <- ESL.
        exact (c2_site1 Q x m F fc ra gp tp t0 t1 t2 (sx32 (Z_to_bv 64 (c2_avail_in x))) a1 a2 a3 a4 a5 a6 a7
                        s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 BK MM WB FRM KS).
  Qed.

  (** the loop's exit (+0xf4, a0 = the code) for the final state *)
  Definition c2_X (Q : machine_state -> Prop) (y : c2st) (F : bvmap 5 word) (gp tp s5 s6 s7 s8 s9 s10 s11 : word) : Prop :=
    forall (m' : mem) (fc' : bv 32) (ra' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      c2_book y -> c2_mem y (c2_avail_in y) (c2_avail_out y) m' -> frm0 fc' -> -2^31 <= c2_err y < 2^31 -> c2_err y <> Z_OK ->
      evt psegs Q (MS (mkR ra' (Z_to_bv 64 SP) gp tp t0' t1' t2' (Z_to_bv 64 dlc) (Z_to_bv 64 dst)
                           (Z_to_bv 64 (c2_err y)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 (c2_sourceLen y))
                           (Z_to_bv 64 (c2_left y)) (Z_to_bv 64 C2_MAX) s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      F (Z_to_bv 64 (addr! (AddrU.f_compress2_z + 0x114))) fc' None m' (seg_rom psegs)).

  (** progress: a pass that returns Z_OK consumed input or produced output, under ZLogCompress's loop invariant CI
      (c2_body_prog; the bookkeeping makes every pass a Z_FINISH one) *)
  Lemma C2_PROG : forall x ai ao (m : mem), ZLogCompress.CI B dl x -> c2_book x -> c2_mem x ai ao m ->
    c2_err (compress2_body inb x) = Z_OK -> c2M (compress2_body inb x) < c2M x.
  Proof.
    intros x ai ao m CI BK _ EOK. destruct (c2_refill x BK) as (_ & _ & _ & ESL & _).
    exact (c2_body_prog inb B dl x H_INB CI ESL EOK).
  Qed.

  (** the window invariant across a deflate call (HW_PRES,                             ): HWL, kept by deflate_m *)
  Lemma c2_body_hwl : forall x, ZLogCompress.CI B dl x -> DeflateDeqCore.HWL (c2_s x) -> c2_book x ->
    DeflateDeqCore.HWL (c2_s (compress2_body inb x)).
  Proof.
    intros x C HW BK. pose proof C as [Hdwf HDI Hlbs Had Hz Hleft Hao Hai Hsl Hpos Hout Hblks Hlen0 Htot Hrc0].
    destruct (c2_refill x BK) as (_ & _ & _ & ESL & EFL & _).
    assert (AO : 0 <= c2_ao x < 2^32).
    { unfold c2_ao, C2_MAX. destruct (Z.eqb_spec (c2_avail_out x) 0); [destruct (Z.ltb_spec 4294967295 (c2_left x)) |]; lia. }
    assert (AI : 0 <= c2_ai x < 2^32).
    { unfold c2_ai, C2_MAX. destruct (Z.eqb_spec (c2_avail_in x) 0); [destruct (Z.ltb_spec 4294967295 (c2_sourceLen x)) |]; lia. }
    assert (Hzc : RefDeflateRel.zcall_ok (c2_zc inb x)).
    { unfold RefDeflateRel.zcall_ok, c2_zc. cbn [zc_strm zc_avail_out zc_input]. split; [exact Hz|]. split; [exact AO|].
      split; [pose proof (ZLogCompress.zlength_zfirstn_le (c2_ai x) (zskipn (c2_in_pos x) inb) ltac:(lia)); lia|].
      apply ZLogCompress.bytes_zfirstn_zskipn. exact H_INB. }
    assert (Hdok : RefDeflateRel.DOK (c2_s x) (c2_zc inb x) (c2_fl x)).
    { unfold RefDeflateRel.DOK, RefDeflateRel.DADLER, c2_zc. cbn [zc_strm].
      split; [exact Hdwf|]. split; [exact Hzc|]. split; [rewrite EFL; unfold Z_FINISH; lia|]. split; [exact Had| exact HDI]. }
    pose proof (ZcHwlU.HWL_pres_deflate_m (c2_s x) (c2_zc inb x) (c2_fl x) Hlbs Hdok HW) as H1.
    rewrite c2_body_eq. destruct (deflate_m (c2_s x) (c2_zc inb x) (c2_fl x)) as [s1 r]. exact H1.
  Qed.

  Lemma c2_loop_step : forall n source x, compress2_loop (S n) source x =
    if c2_err (compress2_body source x) =? Z_OK then compress2_loop n source (compress2_body source x) else compress2_body source x.
  Proof. reflexivity. Qed.

  (** the loop from its head, with fuel above the measure: it reaches the exit with the model's final state *)
  Lemma c2_loop : forall (n : nat) (Q : machine_state -> Prop) (x : c2st) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    c2M x < Z.of_nat n -> ZLogCompress.CI B dl x -> DeflateDeqCore.HWL (c2_s x) -> c2_book x -> c2_mem x (c2_avail_in x) (c2_avail_out x) m -> frm0 fc ->
    c2_X Q (compress2_loop n inb x) F gp tp s5 s6 s7 s8 s9 s10 s11 ->
    evt psegs Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 dst) a0 a1 a2 a3 a4 a5 a6 a7
                         (Z_to_bv 64 (c2_sourceLen x)) (Z_to_bv 64 (c2_left x)) (Z_to_bv 64 C2_MAX) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrU.f_compress2_z + 0x108))) fc None m (seg_rom psegs)).
  Proof.
    induction n as [|n IH];
      intros Q x m F fc ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 HM CI HW BK MM FRM KX.
    - exfalso. pose proof BK as (_ & B2 & B3 & _ & B5 & B6 & _). unfold c2M in HM. lia.
    - apply (c2_pass Q x m F fc ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 BK MM (window_good _ (ZLogCompress.ci_DI _ _ _ CI) (hw_ok_of_HWL _ HW)) FRM).
      intros m' fc' ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' BK' MM' FRM' RC.
      rewrite c2_loop_step in KX. split.
      + intros EOK. replace (c2_err (compress2_body inb x) =? Z_OK) with true in KX by (symmetry; apply Z.eqb_eq; exact EOK).
        apply (IH Q (compress2_body inb x) m' F fc' ra' gp tp t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7'
                  s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6');
          [| exact (ZLogCompress.c2_body_CI inb B dl H_INB x CI)| exact (c2_body_hwl x CI HW BK)| exact BK'| exact MM'| exact FRM'| exact KX].
        pose proof (C2_PROG x _ _ m CI BK MM EOK). lia.
      + intros ENOK. replace (c2_err (compress2_body inb x) =? Z_OK) with false in KX by (symmetry; apply Z.eqb_neq; exact ENOK).
        exact (KX m' fc' ra' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' BK' MM' FRM' RC ENOK).
  Qed.

  (** the loop as compress2 enters it: at the output refill (+0xa4), the output cursor empty *)
  Lemma c2_loop0 : forall (n : nat) (Q : machine_state -> Prop) (x : c2st) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    c2M x < Z.of_nat n -> ZLogCompress.CI B dl x -> DeflateDeqCore.HWL (c2_s x) -> c2_book x -> c2_mem x (c2_avail_in x) (c2_avail_out x) m -> frm0 fc ->
    c2_avail_out x = 0 ->
    c2_X Q (compress2_loop n inb x) F gp tp s5 s6 s7 s8 s9 s10 s11 ->
    evt psegs Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 dst) a0 a1 a2 a3 a4 a5 a6 a7
                         (Z_to_bv 64 (c2_sourceLen x)) (Z_to_bv 64 (c2_left x)) (Z_to_bv 64 C2_MAX) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrU.f_compress2_z + 0xc4))) fc None m (seg_rom psegs)).
  Proof.
    intros [|n] Q x m F fc ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 HM CI HW BK MM FRM AO0 KX.
    - exfalso. pose proof BK as (_ & B2 & B3 & _ & B5 & B6 & _). unfold c2M in HM. lia.
    - apply (c2_rout Q x m F fc ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 BK MM (window_good _ (ZLogCompress.ci_DI _ _ _ CI) (hw_ok_of_HWL _ HW)) FRM AO0).
      intros m' fc' ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' BK' MM' FRM' RC.
      rewrite c2_loop_step in KX. split.
      + intros EOK. replace (c2_err (compress2_body inb x) =? Z_OK) with true in KX by (symmetry; apply Z.eqb_eq; exact EOK).
        apply (c2_loop n Q (compress2_body inb x) m' F fc' ra' gp tp t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7'
                  s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6');
          [| exact (ZLogCompress.c2_body_CI inb B dl H_INB x CI)| exact (c2_body_hwl x CI HW BK)| exact BK'| exact MM'| exact FRM'| exact KX].
        pose proof (C2_PROG x _ _ m CI BK MM EOK). lia.
      + intros ENOK. replace (c2_err (compress2_body inb x) =? Z_OK) with false in KX by (symmetry; apply Z.eqb_neq; exact ENOK).
        exact (KX m' fc' ra' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' BK' MM' FRM' RC ENOK).
  Qed.
End C2.
