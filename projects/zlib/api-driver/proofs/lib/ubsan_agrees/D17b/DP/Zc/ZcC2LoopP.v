(*                      (         's G10 speed helper,     ,     (3)): SPEED-ONLY SUPERSEDES of          's          
   Statements unchanged; two proof sentences only: srep_zc_nohdr's EG takes the gzhead field of dcoreq by one projection
   (f_equal of a match) instead of a 45-way injection;                    's extent-cell bound states the cell size by
   change (4096) instead of cbn, which unfolded the schedule inside the cell. *)
(* zlib 1.4 (      ,           ;              's ZcC2LoopU by                     ): the loop is compress2_z's now
   (compress2 and compress are 32-byte wrappers over it). Its control flow is the 1.3.1 loop's at compress2_z + 0x9c ..
   + 0x10c, with other saved registers: s0 = destLen's cell, s1 = dest (1.3.1: sourceLen), s2 = sourceLen (1.3.1: the
   cap), s3 = left (1.3.1: source), s4 = the cap 2^32 - 1 (1.3.1: left). The two return pcs are fa_zalloc_hook+0x10 and fa_zalloc_hook+0x58.
   The comments below still give the 1.3.1 offsets. *)
(* mmap-port            (ZC_P,                      ): the PLAIN twin of unit-d's ZcC2LoopU.v (md5         ), made by
                    the DU modules -> their DP twins, AddrU -> AddrP, compress2's offsets - 0xc from + 0x40 on
   (the plain body has no destLen traps). U header follows. *)
(** *                  compress2's deflate loop on the plain image (unit-d's ZC_U text, P twin by mmap-port). The machine loop

      do { if (avail_out == 0) refill out; if (avail_in == 0) refill in; err = deflate(&stream, len ? 0 : 4); }
      while (err == Z_OK);

    (compress2+0xa4 .. +0xf4 on the UBSan image, the stream at compress2's sp) against the model's [compress2_loop]:
    one pass per [compress2_body], from the deflate contract over the zc stream ([ZdStmt2DP.deflate_stmtP] at
    [srep_def_h HK_ZC] and the trivial trep,             's        /        rulings), the passes bounded by the measure
    [c2M] under [C2_PROG] (each Z_OK pass consumes or produces: a Section hypothesis, discharged by the model's
    progress lemma).
    This part: what a deflate call keeps (the client addresses outside the output, by the call's munch), and one pass's
    deflate call ([c2_call]). *)
(*                      (      G10, r2): decimal addresses: 4 literal(s) of r2a held an 11-15 code or data address in DECIMAL, which       's rs2 relabel
   (hex only) left unchanged;                           wrote them by rs2's own map (11-15 twin -> r2 twin, same
   file, name and size; offset kept): 4 as symaddr ((SymR2P.s_<sym> + 0x<off>)%Z) (AddrP form first, SymR2P since rs5 added the symbols). *)
(*           decmap: added for the decimal-address relabel *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import SymAddrR2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require SymR2P.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zc Require ZcRep0P.   (* srep_def_zc0P, DEF's stream (C1p rider) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate InflateHead.
Import -(notations) ZIface DeflateState InflateState Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.   (* the build's address table: qualified names only, never Import *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require ZRepP.   (* hook_kind, HK_ZC, gzh_addr: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zd Require ZdRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require ZdDeqU.   (* srep_def_h: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require DeflateDeq.   (* dcoreq: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zc Require ZcStmtDP.   (* zcX: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zc Require ZcModel.   (* deflate_gm_null: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Malloc_ifaceP.   (* rw_cells_app: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require ZRepLawsP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zd Require ZdLawsHkP.   (* zs_cur, cur_ivl, curf_hk: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec Require ZLogCompress ZArmsFacts12.   (* CI, c2_body_CI, bytesZ: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require DeflateInv DeflInvCore RefDeflateRel RefDeflatePost.   (* DI, dcore_entry: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZArmsD.   (* dslp_window_bad: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zc Require ZcProgU.   (* core_prog: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require DeflateDeqCore.   (* HWL: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zc Require ZcHwlU.   (* HWL_pres_deflate_m: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require DeflateHdrpDef DeflInitLib.   (* E7.0f: HDRP, sLM: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.   (* addr! *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.   (* br_t / br_f *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (*      LibRepP -> Tr2 *)   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sp Require Import ZdStmtDP ZdStmt2DP.   (*      ZdStmtDP ZdStmt2DP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ZcC2LoopP () := KReplay.lz_vm "#$zRI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX?0C99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees6Malloc<!s,%Blocks5block!t:>Z00I:!t:U8ZlibSpec6zmodel6ZIface5zstrm!syi<DeflateState=d!s3%_state!t/i8GzHeader9gz_h!s0$00C;!t#U4D17b2DP2Zd6ZdRepP:srep_def_hC:!sw]5ZRepP5HK_ZCK!yhC2C!v2f>!w;&HdrpDef4HDRP!{225Logic2ex!{&/!s@-3and00!t[W2DU!va%DeqU4DEQs!wTi<!wT'0_hz!wVfhk_za!snjf!sne6hk_hdr!vJi;dsk_ranges4!sxi9dsk_legal!svi7dsk_sym!yx]9ZdRdiDefU!sr$rdi!{I:q!{-Y!#4x?9ds_gzhead!#:&=Z01C!|j8not!t`xstatus!t%t;EXTRA_STATE!t't:NAME!t&z=COMMENT!u1{HCRC!t&%I!#>$U2E18DSLayout7ds_ptrs!#:Ypat!#6%g8z!st$hzC!u\b6p_strmC56Stdlib6ZArith6BinInt1Z2lt!sB<6modulo!|}@2!t$>e!sB<3add!sC=pow!#DZF1!w,fgzh_ad!#8Rc4DS6p<ds6p_scalar!~pu:set!#5V%!t{g;!t{$array!tzh9TreeM!s0$tree_len!#?ki:!#<G+!#;NkizesP!#=<mbyt!tld!yZ-windowA!swg:!sw$prev!sunhead!tloen!sud!wT&=!wT$locks_hz!szi6dsk_wr!yEnapart!#C[minv!}zg:!#3v%Deq4DREL!#DW\8ZdHzNewU4HZ14!#5btds!yK$ing!t&t>!t&,_out!t-x!z_$_star!t-u;ds_str!t'y<ds_lookahead!y5]!#Q`%6dcell!#;qt=ds_high_water!tud7deq_gze!#]1;4prod!#L`h4Prog3blk!#[Os5c!#\P$!#3/q6dcoreq!#On8or!#OnvMIN_MATCH!t%t?ds_match_length!#3cxrev!t-~!u7&!~^y=!u6'!t3$!t,g!#d-%7arr_len!yDuds!#B,%!t%t7!v'&!t#x!#6_Z!z=E!#:z%buf!|Nxdyn_ltree_fc!t/~ree_dl!t/|d!u8~!u8$d!u8{=ds_bl_!u6{!t,/!u4v;!t,%count!|f{p!t#t8ds_dep!#7wh!#<K,5!sH$!t}t<ds_hash_size!#3kwlit_buf!t-x;ds_sym_nex!y9vL_CODES!t#uD!t#z8B!u%{8ds_leve!~Dh!#uv&InvHash6hc!#Qlj!u&09ds_w!{>l!}A-:prev!sM%!#mw77f_equal!#c\<eqb!#J`<bool!$&C-!#p\11!#zcC!sH=!t&%1!#fd<eqb_eq!sf=list02I4!sf&9micromega:ZM!s1';!s{%!w-$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!t5K4!sO67EnvRing3Pol!wX/!#jV53!vBN1!wbB1I!sFA!wV76VarMap1t!tX8!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!w6C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!xh8!t|34K!t|L1!y6>5PExpr!{bF3Op2!xm?!uO$!t8F1!vY<8B!u#&C!zN@CZ!sT$Checker_sound!sXA=!sX0C!y><4find!#5O73and!#rCX!#8q?:GZIP!#z=y7ds_wr!#E8h!$5|-h_extra!v&uds_gzindex!#8n;4land!uGp=!uG+!#UIj!$6<17hstr_ok!u+p8gzh_name!s|p;gzh_commentK!#_':1!s@<2!#>5A2!#@;76eq_!#6/4!sB%5False!$9Y94True!#@69!sB%!$0M89!s{$_ind!$$^V3Lib5Frame3ivl!$'~V7Dsl!wD$D!{]$6d!$@\%!$Ct]8ProgDeps4bptrI8!tcYZlib2zt00!sg_4zobj!uCY!v7'5VmRep>!uP$inj_!#k_[!$&>'DPImg5pseg!snf:PAEF_BLOCK!sse8!ss$EXT!zJ[4Step8rw!vD%I!{8[Cells4cell00K!skf4C!$NE?7Z_to_bv!t9g2C!};e9d_sched3!ssj!zz$_n!uUg1!t`W4!t]$Prelim7z!#lO\6Common3Dsl8DslBytes4byte!ssf!vJ%!w=$_ext!w?f5d_cfgI!#Mj?0C!sE;6!vE&!sF13Nat3sub!x9g5!tJ<3app!sC,5Lists7ListDef3map!#:H`5munch!sjbwmono!$+V`c9ZcC2LoopP4woutC<!stj8Img!tt$B!#5_&_img_frame!#Id5;ZifyClasses7rew_iff!#W9<of_na!$??<3ma!#F-<3sub!tOB5mkrel!#Zf8iff_sy!$A#34Znat5Nat2Z7inj!u5$!t3A6mkapp!$@n+5!sn$8PeanoNa!{K+!t7>;inj_sub_!ue6!sM-9is_nonneg!v2<8max_spec!#Q$H3!#P`D3C!}S`:!yH%size!#^39x01!$%:f7!#J8%4c2st00!{el2C27c2_bo!#K+h!tu'9c2_in_pos!s|o;c2_avail_in!s~o<c2_sourceLe!t#t!u#%!$6Ai!t#'7c2_left!#6Sk6c2_outI!#9?96Forall!$P2b!t?-5c2_ai!suqo!suplf!supsl!supf!#o5g!$-5%8Z_FINISH!#6x;>pow_po!#7HC:pow!sJ'!#6{49SatDivModCZ_mod!sP&!s{C7div_mo!$S1=mu!#np=div!sC<=mod!uN$bound!sMAneg!sM25!uL$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#EI;:comparison00!v9=!sL%!$Va=ltb!#4$n6C2_MAX!t><6ltb_lt!#=7H5!#=7D7!#iEE3!sJF!t9F4!w+=eqb_neq!#BI78!#\t$_r!#Hq;4negb!}en:Z_NO_FLUSH".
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
    assert (IMG : AddrP.img_hi < ATOP) by lia.
    intros a Ha HC HX. split; [| intros W0; apply WM; exact W0].
    apply MU. rewrite wa_unsigned by lia. apply outside_of_forall.
    assert (WHERE : sp0 <= a \/ (AddrP.seg2_lo <= a < AddrP.img_hi)
                    \/ (exists b, In b LB /\ blk_addr b <= a < blk_addr b + blk_size b)).
    { destruct HC as [H1|[[H1 _]|(b & Hb & Hr)]]; [left; lia| right; left; lia| right; right; exists b; split; [exact Hb| exact Hr]]. }
    (* every block of LB lies below ATOP *)
    assert (LBlo : forall b, In b LB -> blk_addr b + blk_size b <= ATOP).
    { intros b Hb. pose proof (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HP (SUB b Hb)) as (_ & _ & _ & R & _). exact R. }
    constructor; [| apply Forall_app; split; [| apply Forall_app; split]].
    - (* the stream struct, in the caller's frame below sp0 and above lo *)
      cbn [fst snd]. unfold ZSTRM_SIZE. intros Hin.
      destruct WHERE as [W1|[W1|(b & Hb & Hr)]]; [lia| lia| pose proof (LBlo b Hb); lia].
    - (* the stream's blocks: heap blocks that are not the caller's *)
      apply Forall_blk_ivls. intros b blk Hb Hblk. cbn [fst snd]. intros Hin.
      destruct (BLK b blk Hb Hblk) as [INX NIN].
      pose proof (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blk HP INX) as (_ & _ & _ & R1 & R2).
      destruct WHERE as [W1|[W1|(b' & Hb' & Hr)]]; [lia| lia|].
      assert (NE : blk_id b' <> blk_id blk).
      { intros E. apply NIN. rewrite <- (nodup_map_eq blk_id LBx b' blk (DP.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) (SUB b' Hb') INX E).
        exact Hb'. }
      pose proof (DP.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP (SUB b' Hb') INX NE). lia.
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

(** ** The window the patch-14 guard tests (E7.0's deflate_stmtP premise): DeflateInv's di_bs0 / di_ma1 cover two of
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
  ZdRepP.srep_def_h ZRepP.HK_ZC m L (fun _ => None) pv z ds -> DeflateHdrpDef.HDRP gzh ds ->
  ds_gzhead ds = 0 /\ ds_status ds <> EXTRA_STATE /\ ds_status ds <> NAME_STATE /\ ds_status ds <> COMMENT_STATE
  /\ ds_status ds <> HCRC_STATE.
Proof.
  (* r16 (            ): dsk_legal no longer excludes the header states (di_live dropped); HDRP does at gzhead 0 *)
  ltac2:(KReplay.run1z (kr_t_ZcC2LoopP ()) [] "#%KIp%1p%2p%3p%4p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1O1S14!s/'5O1O1g002;S16Q10Q11Q!sD'pB1000g002]Q16g003;!s;-4IS17g004gg006:S18g007[g0094g00:ES19f5f4Q!sL$;MS1:Q17O1pB!u%%;f3f2f1O!sD$of1f2O2g00=GS1<Q18Q!sv$=aS1=g00><S1>f4f0O2Q!s7$?BS1?g00@US1@Q19!u;$A]S1A!s3'BeS1B!s3$f8f7Q1;f6f5f0O9!sg%CnS1Cf4O1!s5%E@S1D!s5,FPS1Ef4!so$G^S1Ff4f5O2!s$,i203ds'pB0120!sZ%HjS1G!ud%IDS1H!se&J_S1IO3!sJ%K=S1JQ!sM'KVS1K!sM&M1S1LO3!tO$Q!sJ'Q!sE+NNS1M!sE=OjS1N!sE%!sB4QIS1OO3O1!u2'f1!v~$=Q1>f6!vq&Q1?Q!vg&Q!vb&Q!v]':f9Q1;f8f7!v]&Q1Cf6!tY&D!s0+E!s0%Ff6f7!vI/!t8&7f1!t8D;f:Q1;f9f8f1!t8+7!t8+!s0'E!s0%Ff7f8!t62!uq%Hf8O1Q!w=&!v10!s>$!w-8!s@$M!s@<!v|5!s=$!vw10Q1>f9f3!u_D>f=Q1;f<f;f4!u_+:!u_+!s0'E!s0%Ff:f;!u_2!t&=?f>Q1;f=f<f5!t&+;!t&+!s0'E!s0%Ff;f<!va8<O!va9!s>$!va8!s@$M!s@<!va5!s=$!va4!uQ=Af@Q1;f?f>f7O9Q1<!sn$7Q1<g00ReS1PQ1P!s=+g00SoS1Q!su<EfDQ1;fCfBf;f2f1f0O<i212gh!~6$1O2i221p!s3$!~R$31S!s3$!v2%Cf?!vt+!s0'E!s0%Ff?f@!vt8@!vt:@!vt<@!vt<@!vt9@!vt4!#7[$f0!vJ%Q!vE1Q!v@>GfFQ1;fEfDf=!v@'!v:'!v5'!sxQHfGQ1;fFfEf>f3!sx7!vz&C!vz+!s0'E!s0%FfCfD!vz8D!vz:D!vz<D!vz<D!vz9D!vz>!uwIJfIQ1;fHfGf@f5!uw1!sgHKfJQ1;fIfHfAf6f2!sg,!vX&G!vX+!s0'E!s0%FfGfH!vX8H!vX:H!vX<H!vX<H!vX9HO!zT@!uf=MfLQ1;fKfJfCf8f4f0O<!u`&J!u`+!s0'E!s0%FfJfK!u`0CfK!sS+!s0'E!s0%FfKfL!v36L!v3:L!v3<L!v3<L!v39LO!#5W6CfM!tz+N!tz+!s0$FfNfO!tz-DfO!sG+!s0$FfOfP!uA4P!uA:P!uA<P!uA<P!uA9P!uA8DfQ!tn+R!tn%RfS!tn&g00U@S1R!xi3fWfUfBfTO6!u;+g00VKS1Sf>O1fU!#B,&WRS1TQ1IfB!uf-g00WnS1UfBg00XNS1VQ14O1S1WO2Q!#Bi+XlS1Xg00YHS1Y!sR$YeS1ZQ1VQ12Q!#GQ$S1[Q1Vg00ZBS1\!s>$\!sA&!s$$2S1]O2Q1ZQ!sO$Q15!s;%^!uU'ZgS1_Q1;Q1HfMO1f:!tL'\2S1`fWfBf>g00]CS1afMf:O2O4!sG%^_S1b!sG$M!sZ'_oS1c!y1&g00aGS1d!s5,bXS1e!s5,cfS1f!s5,e6S1gfWf>!su,fGS1h!s91gVS1i!s91heS1j!s91j4S1k!}U+VfMfBf>O5!sC%kHS1lfW!s;&!uC&lUS1m!xB$>fMO4g00meS1n!sK&3!yG'!s$?!{50T!{5:T!{5<T!{5<T!{59T!{559Q!zi6YfWfDfV!zi-Q1SfAO1fX!tn&!z_$E!u80UfEQ!zM/Q1XQ1YfEQ!ye%!yU%Q!yP+PO1f=!sO&`fZfEfAQ1afPf=!yF&Q1b!s=$P!sK&c!}D%=Q1d!s0+e!s0+f!s0+gfZfA!s\+h!s40i!s40j!s40!xl,YfPfEfA!xl$Q1lfZ!s6&!td%mfXfE!s^$4Q1n!sA&!x]SSfBO1fY!vl/F!vl2F!vl7F!vl:QO1f>!vl+[fFfBQ1afQf>!vl-[fFfQ!vl+!#4r&d!s0+e!s0+f!s0+gf[fB!s\+h!s40i!s40j!s40!vl,ZfQfFfB!vl+[!s6&!vl'YfF!s^$!vl$!sA%3!vjPHfXO!|I9!s>$!|I8!s@$M!s@<!|I5!s=$!#8X3!x;'DO1f[!x;/I!x;2I!x;7I!x;:TO1fA!x;+^fIfEQ1afTfA!x;-^fIfT!x;+T!x;+!s0'e!s0+f!s0+gf^fE!s\+h!s40i!s40j!s40!x;,]fTfIfE!x;+^!s6&!x;'\fI!s^$!x;$!sA%!x;K!vV$J!vV2J!vV7J!vV:UO1fB!vV+_fJfFQ1afUfB!vV-_fJ!#<Z%Q1cfU!vV+!s0'e!s0+f!s0+gf_fF!s\+h!s40i!s40j!s40!vV,^fUfJfF!vV+_!s6&!vV']fJ!s^$!vV$!sA%3!vTH!{i'\!{i:\!{i<\!{i<\!{i9\!{i8!w}$L!w}2M!w}7M!w}:XO1fE!w}+bfMfIQ1afXfE!w}-bfM!#9s'c!}D%!w}$!s0'e!s0+f!s0+gfbfI!s\+h!s40i!s40j!s40!w},afXfMfI!w}+b!s6&!w}'`fM!s^$!w}$!sA%!w}OUfN!vG7N!vG:YO1fF!vG+cfNfJQ1afYfF!vG-cfN!#9N'cfY!vG+!s0'e!s0+f!s0+gfcfJ!s\+h!s40i!s40j!s40!vG,bfYfNfJ!vG+c!s6&!vG'afN!s^$!vG$!sA%3!vELHf`!{D:`!{D<`!{D<`!{D9`O!#8/<UfP!wn7Q!wn:\O1f!sO'`fffQfMQ1af\fI!wn-ffQf\!wn+\!wn+!s0'e!s0+f!s0+gfffM!s\+h!s40i!s40j!s40!wn,ef\fQfM!wn+f!s6&!wn'dfQ!s^$!wn$!sA%!wnG!v,$R!v,:]O1fJ!v,+gfRfNQ1af]fJ!v,-gfRf]!v,+]!v,+!s0'e!s0+f!s0+gfgfN!s\+h!s40i!s40j!s40!v,,ff]fRfN!v,+g!s6&!v,'efR!s^$!v,$!sA%3!v'D!zs'd!zs:d!zs<d!zs<d!zs9d!zs8!wT$T!wT:`O1!#Ld%Q1`fjfUfQQ1af`fM!wT-jfUf`!wT+`!wT+!s0'e!s0+f!s0+gfjfQ!s\+h!s40i!s40j!s40!wT,if`fUfQ!wT+j!s6&!wT'hfU!s^$!wT$!sA%!wTE!un'aO1fN!un+kfVfRQ1afafN!un-kfVfa!un+a!un+!s0'e!s0+f!s0+gfkfR!s\+h!s40i!s40j!s40!un,jfafVfR!un+k!s6&!un'ifV!s^$!un$!sA%3!ulB!zB'h!zB:h!zB<h!zB<h!zB9h!zB8!w='cO1!#Mx'`fnfYfUQ1afdfQ!w=-nfYfd!w=+d!w=+!s0'e!s0+f!s0+gfnfU!s\+h!s40i!s40j!s40!w=,mfdfYfU!w=+n!s6&!w='lfY!s^$!w=$!sA%!w=Ag00o3S1ofkfe!s7&10GS1p!s7+!vT%g011OS1qfk!wd+!s=&2kS1rfl!s=&!#b&$!s]$Xg014KS1sfkO1g015kS1tfkO1!#7#+Ig017HS1u!s=+g018fS1v!t6%!sL%t!sg&9nS1w!sP%g01;MS1x!tt%!uJ2!ya,l!ya:l!ya<l!ya<l!ya9l!ya5aQ1ofmfg!t[&pfnfh!tg0qfn!vd0Q1rfo!v_6Q1s!sP%tfn!vU0Q1u!s8-v!sK%!vK'!s3$w!sF'x!tL%!vA5g01<VS1yQ!s%~!s%J7Q17O2S1z!s-&{!s-&|!s-&}!s-&~!s-%20!s-&1!s-&2!s-&3!s-&4!s-&5!s-&6!s-&!t6&28!s-&9!s-&:!s-&;!s-&<!s-&=!s-&>!s-&?!s-&@!s-&A!s-&B!s-&C!s-&D!s-&E!s-&F!s-&G!s-&H!s-&I!s-&J!s-&K!s-&L!s-&M!s-&N!s-&O!s-&Pg01=6S2QO2S2RQ16Q2QO1O2S2S!s3/T!s3/U!s3/Vg01>CS2WO2S2Xg01?\S2YfiO1Q2YfoO1!|A$g01A2S2Z!~%%ALS2[g01BgS2\!sJ$2Q1XQ!s:$DHS2]!s:%S2^O2!~{+EhS2_fjO1Q2_fpO1!{F/2^!sM+GHS2`!sM%`!sM3!#40,HgS2a!s1%J:S2bfi!tT$!s:$Q2b!tO%!~L&!|f$!sT'KUS2c!sT1c!sT=LnS2d!sT1d!sT=NGS2e!sT1e!sT=OgS2f!sT1f!sT=QHS2g!sT1g!sT=RiS2h!sT1h!sT=TJS2i!sT1i!sT=UkS2j!sT1j!sT=WJS2k!sT1k!sT=XiS2l!sT1l!sT=ZFS2m!sT1m!sT,!sQ0[_S2n!sQ1n!sQ'!#5i0!#5s/g01]9S2o!#:>$^NS2pfoO1!xt&Q!y2&4!{&$oQ1IQ1w!s?%b!s,'!sF0!#8&%Y!s0+q!tR%!y>&Q!yT&!sV&g01_lS2q!s['!s0%g01aLS2r!s`?!t}%biS2s!yk&Q!z%&!sG0dBS2t!y0&Q!yF&!sG0e[S2u!xM&Q!xc&4!#;:'g01g5S2vf!#:O&O1!#{t$p-0!}k'!s2/=g01hOS2wf0!uz$tfq!s_%2S2xg01iiS2y!s:$2d!s,%c!s,%pfqO1O6g01kDS2zf0Q2xQ!sQ'!sJ&cfkO1O5O2i243InspB0124!#zp&!xM:!y;&1HfpO!#>]8!s>$!#>]7!s@$M!s@<!#>]4!s=$!$7\3GQ2XQ2YfkO1Q2Y!u_$!tS$2Z!#6Q$Q2\frO!#6`'Q2]!s5%S2{!#6[&Q2_fmO1Q2_fs!#6V1{!sH'`!sH%`!sH3!|b1Q2bfl!|2/b!t;%!}34Q2c!sO1c!sO<d!sO1d!sO<e!sO1e!sO<f!sO1f!sO<g!sO1g!sO<h!sO1h!sO<i!sO1i!sO<j!sO1j!sO<k!sO1k!sO<l!sO1l!sO<m!sO1m!sO,!sL/n!sL1n!sL'!|87!|<'!#59$2pfr!}Z%!s,&l!#5Y3!s?$b!s,'!sF0r!s<$!#5Y$!s0$q!tH%!x_&!xu'!sV'2q!sV'!s0&2r!sV@1IQ!#5J$!sB$f!sB4t!xL&!xb'!sB/u!wn&!x+'!#5@+Q2v!tU%!#5;EQ!#56,t!#56'|Q2y!s5$2d!s,%c!s,%pftO1O6Q!#5+$!sL,!sE&cfn!#5+$!#4}Dg01l^Q2X!t}$XQ1yQ2VQ2WQ17f0!s4$!#C}'Q17f1!s9$T!s95S!s95R!s95PQ2Q!s4,OQ17!s4,N!s40M!s40L!s40K!s40J!s40I!s40H!s40G!s40F!s40E!s40D!s40C!s40B!s40A!s40@!s40?!s40>!s40=!s40<!s40;!s40:!s409!s408!s407!s406!s405!s404!s403!s402!s401!s400!s4/1~!s40}!s40|!s40{!s40z!s40!u++f8i253y82i263y84i273y85n2001125000120126127i283y80i293y83!sH&8!sH'5129i2:3y78i2;3y81!sH&:!sH'812;i2<3y77i2=3y79!sH&<!sH':12=i2>3y75i2?1g!sF&>!sF'<12?i2@3y73i2A3y76!sH&@!sH'>12Ai2B3y71i2C3y74!sH&B!sH$112@12Ci2D3y69i2E3y72!sH&D!sH'B12Ei2F3y67i2G3y70!sH&F!sH'D12Gi2H3y65i2I3y68!sH&H!sH'F12Ii2J3y63i2K3y6!tx'J!sH'H12Ki2L3y61i2M3y6!tx'L!sH'J12Mi2N3y59i2O3y6!tx'N!sH'L12Oi2P3y57i2Q3y6!tx'P!sH'N12Qi2R3y55i2S3y5!tx'R!sH'P12Si2T3y53i2U3y5!tx'T!sH'R12Ui2V3y51i2W3y5!tx'V!sH'T12Wi2X3y49i2Y3y5!tx'X!sH'V12Yi2Z3y47i2[3y5!tx'Z!sH'X12[i2\3y45i2]3y4!tx'\!sH'Z12]i2^3y43i2_3y4!tx'^!sH'\12_i2`3y41i2a3y44n210112`!sH'^12ai2b3y39i2c3y42!sH&b!sH'`12ci2d3y37i2e3y40!sH&d!sH'b12ei2f3y35i2g3y38!sH&f!sH'd12gi2h3y33i2i3y36!sH&h!sH'f12ii2j3y31i2k3y3!tx'j!sH'h12ki2l3y29i2m3y3!tx'l!sH'j12mi2n3y27i2o3y3!tx'n!sH'l12oi2p3y25i2q3y2!tx'p!sH'n12qi2r3y23i2s3y2!tx'r!sH'p12si2t3y21i2u3y2!tx't!sH'r12ui2v3y19i2w3y2!tx'v!sH't12wi2x3y17i2y3y2!tx'x!sH'v12yi2z3y15i2{3y1!tx'z!sH'x12{i2|3y13i2}3y1!tx'|!sH'z12}i2~3y11i303y1!tx'~!sH'|130i312y9i323y1!tw&31!sG'~132i332y7i343y1!tv&33!sG&31134i352y5i362y!tt&35!sF'3136i372y3i382y!tr&37!sF'5138i392y1i3:2y!tp&39!sF'713:i3;1yi3<2y!tn';!sE'913<i3=1ti3>2y!tl'=!sE';13>pB013=S2}Q2Y!#Jf$YfsO1f1O6!#AV&!sA'O1!s2&sO1O1O3g01m;S2~Q1H!#cp&2g01mXS30g01n8S31Q30!$]I$GQ30Q!sR%!#Pa%2f0O3Q30!sB0q!sB1p-0f1!tV%f_!#O'+TQ1IQ1H!#D\$S3!#OU'6Q17O1Q!$cA%g01nRS33!sc$!#Gu'TQ1If_O2Q1Tf_Q1^!#B@$S34O2n010!s#$20!#MY&!#?u$HfyO!#PR8!s>$!#PR7!s@$M!s@<!#PR4!s=$!#PR/S35i3?2GZpB113?i3@2G0!s2$@!v4%!vU+!#RA%2S36g01o4S37!#J3&f^!u/&!#=Z$=!s^+f1!w`$!sP-2f!#PN'S38!s;&1f0O3S39!s^,2f1!s^&S3:!#GB%3:!sU&3f2!sj'g01oT!t4%f!#=t$!v|%1!v}$000i3A1m!z?$Ai3B1n!s1$!#CA%Q38!u`$A!s+$Bf0Q1Hfs!u]$f!#L_+!s:+!uW'g0204S3;g020TS3<g021@S3=g021lS3>!sI%2US3?!s1%3>S3@Q3@g023]S3A!$JG%3BQ!sS'4<S3C!s1&e!s-%5F!$Ju$2S3DQ!sp$Q3@Q!sc$2S3EO3!s;'AO2S3FO3O3g025dS3GO2Q3;Q3<Q3=!t0%Q!t'$Q3DQ3BO3!s:'EQ!s]%Q3GO2g026PQ3<O1!sp&70S3H!s7$g027P!tc%7n!x2$O2f1g028L!{j$O4g028j!{v&29HS3Ig029lS3J!s;':WS3Kg02;6S3LQ3Lg02;VS3Mg02<6S3NQ!sQ&Q3KQ!sG$Q!sB%ZS3O!tI%=ES3P!wG$2!v7+Qg02=hS3RQ!sA&3O2S3S!t_$>OS3TO7Q1:Q3LO1Q3I!t27Q!tI9Q!tD$Q3QQ3Rg02>o!t+$!{c$UO4Q!t#1!sh@SQ3RQ!s[+O8O8g02?R!sY,M!wB$@4f0f2Q31Q30Q37!#4|&g02@ff0f2!{s&dg02AR!t[%f1O3O4i3C4__ffpB213Ci3D8__varmap!s8$Di3E5__wit!s5$Ei3F4__x1!{m$Fi3G4__x2!s4$!#M+%Q!}=%17f!$1g$S3VQ3V!||%!s++13F!s+$G!|B%uO1Q1Hf{O1f7f1O4i3H7__arith!tE$H!|Y,z!|Y&g02B1S3W!s@,{!#5U9{!#5U%S3X!#5>4{!#5X%S3Y!sC:NO3S3Z!#5^1{!#5^%S3[!#5a&f!#T'$Z!sK0g02BLS3\O3Q2ZQ3X!s+$Y!s+$ZQ3[!#6A&]!#nf+2ChS3^f|O1Q1[!#^h-3]!tP-H!sG%IO3!$v=&!sI$XQ16Q3H!y0$p-0g02EAS3_!t}%!#{-'2FXS3`f}O1!#`d$!s2%g02H4S3ag02HRS3b!t0%VQ1\!s%O!$Wo+!s$:S3c!ul%!uA&3`!uA+i3I1xi3J1ln10113I00021013J0!#X,,3Yg02ImS!{2$KHS3e!uU$!sn%!#WG&!v}$dg02L^S3f!sG6!tR'!x_1|O!#;p:|O!#;p:|O!#;p7|O!#;p0fx!y20}O1Q!y,'!s;0!zh%g!s>5!zc$h!s>5!z^$i!s;2!zY$j!#=:&!w1'^f~!ym4!sv/~!tN+k!s>5!tN$l!s>5!tN$m!s;2O!#`W&!zr/p+01!$nj&!zu0k!zu1Q3_!sl%!$#I&3`p+01A!zn,!s5&Q3aQ3b!s}'!yo4!t>/!yh@lQ3dQ3e!tC$!s]+!ya,m!sE$f!sE9!y_,!v8-!tH+!vk$n!sA8!vn$o!sA8!vq$p!s>5!vt<A!vt7n!vt4!so+!vw1B!vw1B!vw/A!vw;A!vwGo!vw%!wh+!x6,!vz'p!vz%!sH<!}\6!tL+!}_7!sC+M!sC?!}e4!s@+!}h/0!wc3B!xA+q!sA8!xA$r!sA8!xA$s!s>5!}_$t!xD9C!xD6!sg/C!t]&!xV8C!xV5E!xV1E!xV/D!xV;D!xVF!tc4MO3!xh,C!xF+D!xh-!sZ4N!sZ&f!sZ<!tj$3W!w~3!$w1&S3uO1S3v!xc6!$w:&S3wO1S3x!sI;!wl$yO1S3z!sF8!wt${O1S3|O2S3}O2Q3uf2g02N7S3~!sW0E!te'4!y^4E!t]'41!sA8NO3S42!s>5OO3S43O2S44O2S45f0O3f9O2i3K1EpB013KQ3veQ3WQ3xQ3}Q3w!tk%QS46Q40Q45Q3~Q41Q44f0O3!sd%!s_'x!s_%zQ3|Q3yf2Q!sZ+46!sZ%!sc$2Q43!sc%!se1zeQ3{!s\846!s\=|eO4O4O4i3L3_H0!s=$Li3M2HR!s2$M!#NZ$n2011!#NX&!s/&i3N1H!sK$Ni3O2_!s2%O!sW=O4i3P1GpB213P!s+$@!s+$N!s_$?!s+$@Q!#PQ$36g02Nk!#Tz1q!|P%!#Tw6Q!#Tr$^!#Tr0^O2Q1Tf^!#Tr'!se%32Q34Q35!$Z`&Q1Hft!t&Db!t&1b!t&%b!t&+!sc@c!sc1c!sc%c!sc&!}|-H!#?$$!#Go+3g!#3Q%JQ3h!s1,iO1!s-$j!#6-&!$Ta'!tN8e!tN1f!tN%f!tN&g02OK!s`4!s6+6!#u:$f0g02OgS47g02PDi3Q1o!#4F$Q!#4F$!y-&R1e!x;$Rg02P`!tO&gO2f1O6Q!sc$Q<!uh/p!#74&!uk-q!u`,r!s1,s!uk&t!uk/O2!y]-L!yc%!zD+0!zD3!zp%!zj2!sL9!zQ&i3S1bn0113S01020101f0f<!tE&!{&%Si3T2E!{B%T!t'%i3U2EQ!s2$U!t7'11!t78Oi3V2D!}$%V!tc=i3W3_H4!sM$W!u^2!t#9Ni3X3_H3!s3$X!sSEY3_H!~z%Y!sSEZ3_H!#Q?$Z!sSC!s+$L!sLHO!sLBLi3[2LG!s2$[!xUhNi3\2A!w|%\pB0121!sX21!#d:$I!s~022!sLH3!sLC!tlE]2D!y^%]!ufG20!sL7!t@%i3^2HD!sR$^!t+'_3gzh!s3$_i3`2ds!s2$`i3a1z!s1$ai3b2pv!s2$bi3c1!|r%c!s+$Ao").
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
Definition wout (W : list (Z * Z)) : Prop := Forall (fun iv : Z * Z => snd iv <= AddrP.img_lo \/ AddrP.img_hi <= fst iv) W.

Lemma Forall_disjoint : forall W A n, Forall (fun iv : Z * Z => A + n <= fst iv \/ snd iv <= A) W -> disjoint_from W A n.
Proof.
  induction W as [|[l h] W IH]; intros A n H; cbn [disjoint_from]; [exact I|].
  inversion H as [|? ? H1 H2]; subst. split; [exact H1| exact (IH A n H2)].
Qed.

Lemma wout_disjoint : forall W A n, wout W -> AddrP.img_lo <= A -> A + n <= AddrP.img_hi -> disjoint_from W A n.
Proof.
  intros W A n H L1 L2. apply Forall_disjoint. eapply Forall_impl; [| exact H]. intros [l h] Hl. cbn [fst snd] in *. lia.
Qed.

Section ImgFrame.
  Context {rc : runConstT}.

  Lemma rw_cells_img_frame : forall (m m' : mem) W A cs,
    rw_cells psegs m A cs -> munch W m m' -> wmono psegs m m' -> wout W ->
    AddrP.img_lo <= A -> A + Z.of_nat (cells_size cs) <= AddrP.img_hi -> rw_cells psegs m' A cs.
  Proof.
    intros m m' W A cs H MU WM WO L1 L2. eapply rw_cells_transport; [exact H| exact MU| exact WM| apply wout_disjoint; assumption].
  Qed.

  Lemma allocinj_cells_frame_out : forall (m m' : mem) W (d : dstate bptr DslZlib.zt DslZlib.zobj),
    allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d -> munch W m m' -> wmono psegs m m' -> wout W ->
    allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d.
  Proof.
    ltac2:(KReplay.run1z (kr_t_ZcC2LoopP ()) [] "#&V{p%1p%2p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1g002;Q10Q11Q!sG%9O1S1:O1pB1!t7$;Q1;g0270S1<g02Q[O1g02R]g02SiS1=g02U2S1>g02V3S1?O3g02W6S1@Q1>Q1?g02XGS1Ag02YOS1Bg02Z\S1Cf3f0O7g00=aS1Dg02[gS1EQ1Af4Q!sL$04S1Fg02\mS1Gg02^2g02_7S1HQ19g00XNS1IQ!uX$2!tb$6PS1JQ1GO1O3S1KO4Q1DQ!sy&g00YHS1LQ1BQ1IQ!v/%MO2S1NQ1FQ!t/$_]S1OQ1HQ18g02`bS1PQ1=!u<%f1O4O2O1!sS%Q!sN-aoS1Q!sN6!tX'O3!tW0Q!tR,6O1S1RO2S1S!tR+c<S1T!t&+dAS1Ug02eIS1Vg02fVS1Wg02ghS1X!tB11O2!tF24g00=GS1YQ1<Q1:O1S1ZQ1ZQ1Dg00HjS1[g02i1S1\g02iPS1]Q1:f0O2S1^g02j0S1_g023>S1`Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%Xg023]O1!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$>S1aQ1]Q1VQ1WQ!%a3-2O4O1S1bO2O2O3!%bE%5Q1C!%b2'jGS1cQ1ag02kLS1dQ1:g02kiS1eg004IS1fQ1:Q1HQ!%f{$gQ1bO4f0O3O2!%b--O2i204restpB0120!t@$2g02lES1hf3f5f4O3g02mIS1iQ1Af6f5!s7$nMS1jf5O1Q!%g<&Q1AQ1BQ1Cf7f5O7!%h;$!s+/f0!uA&6!sN$!%fL/7Q!%f4&!%e_'Q!%f&-4!%f&7Q!%e}-4!%e}@7Q!%ej&Q!%ee&Q1U!wD64!%eQ8Q1YQ!%eD&Q1[Q1\Q1^Q1_Q!x4;5!x4%k!x408!x4+Q!x/$Q!x&$Q1eQ!wx&gQ1k!wp9!wh/!uM,8!vWB5!vWE5!vWA8!vW=k!vEf6!vE%l!vE09!vEFl!vECQ1hf7f9f8O3Q!z{%:f9O3Q1jf9!zv8;f9!zv@:!w2B7!w2E7!w2A;!zcK8!zcj9!wD%m!wD0<!wDFm!wDED!su,!uK;m!u9f:!u9%n!u90=!u9Fn!u9AQ1hf;f=f<!yU+>f=!yU%=!yU8?f=!yU@>!xKK;!xKj=!v8%o!v80@!v8Fo!v8C!tWR>!tW%p!tW0A!tWFp!tW?Q1hf?fAf@!wg+BfA!wg%A!wg8CfA!wg;!uAL@!uA%q!uA0C!uAFq!uA9!tF-]Q1:f1O2!tM?A!tM%r!tM0D!tMFrO4f1!tM3Q1hfCfEfD!v`+FfE!v`%E!v`8GfE!v`;!u:-3!u:AC!{E+!u7'G!u7F!sj1D!sj$4f4!uI7FfHfG!uI+IfH!uI%HO1g02B1S1s!tF&JQ1I!&&=-ZBS1tQ1t!s:'tQ!s50!s;/!wM$u!#CiDv!#@w1JQ1LQ1vQ!&$8$w!#9E>H!#9EDH!#9E4S1xO4S1y!tA6RO2S1z!#41GH!y~%{!#442S1|O4S1}!~aTI!sw%~O2S20!xi-K!wI/Q!wD?!s2+!w<E21!ydC~!#3_>S22O2S23O2S24O2g02o[S25fKfJfI!vh$KfDf2f1f0g031@!{c08O2S26!v%1{O2S27O2S28O3S29!sW$fg031gS2:Q26O1S2;g032GS2<g00J_S2=g032dS2>!v@1!s%+7!ui1?O1S2@Q2:Q27O1S2A!|p%S2Bg033A!to$f!tx%O1Q2:!tR%O1!s?$\g033!sD%fQ2:f1!sI$f0O1O3!sZ%f1f0O3g034C!s1$2O3i211y!vP$1i221x!s1$2Q26Q2;g01n8S2C!sv$;O2Q28!tM$fQ2<Q2=Q2>!sl&2i231m!sa$3i241n!s1$4S2DQ2@Q2AO2g034f!tt%!u;'f!v\%5L!ue$!s%%Dg035lQ1a!s^$!tG%@O2Q27Q2A!s7'AO2OBO<f4O4S2EQ!v:$6SS2FQ20O1S2Gg00XlS2H!tr$:!s<$O2S2IQ2F!xN&:O2S2JO1S2KQ!sN,J!sN%Lg0378!uW%!tV$:!{t9K!#5Y%!s[$MO2S2Ng01A2!&1@$WR!sh$MO2!wX'<!s7'S2OQ2M!zw%D!tN$MQ2=!sO,OQ2=O3O!z~$P!w2+!tY?L!tY,O2S2Q!v|$Jg020TS2RO1Q1<Q2RO1g028LS2S!yK$g028jS2T!s3'<6S2Ug029lS2V!s;':WS2Wg02;6S2XQ2Xg02;VS2Yg02<ZS2Z!x3$2>oS2!u2$!{L22?!{D/\O2S2]g037ZS2^Q!sX&vO2S2_O4g02>OS2`O7g02?RQ!tR&Q2YO2S2ag02@4f0f2Q2Cg01mXS2bg01o4S2c!vY%2bg02@ff0f2O2Q2cO3dg02AR!vr$=f!~|$S2di254__ffpB2125i268__varmap!s8$6i275__wit!s5$7!wf$\!tu$f0i287__arith!sD$8i292z1!s2$9i2:2H!s2%:i2;5cstr0!s5$;i2<4cstr!s4$<i2=3LR!sA%=Q!{%$Q2GQ2IQ2KQ2LQ2NQ2PQ!x4'Q!x//Q!x&&Q!w}&Q2U!vG,WQ!wi$Q2YQ!w_&38AS2e!uw$_Q!wh,!&<J$3Q!wK,!#4K7!s%5t!s+'!s/+3O1!s$GS2fO2S2gO4Q2`O7Q2aQ2d!wH%!w<%!w3,!#;-%!tu'Q2fO2f!vK%8!w/%!w%%!vx%!vp%!vi'!sd'2:g038dS2hQ1K!tP$!sn%eO;Q1sQ1yQ24Q!#8[+wQ1xf@!#8[$!wV~Q2]!w9$!wW2M!#81$i!v:F2\Q1w!v,M!u@~!u:%i!yV-5O1S2jO2S2k!yq&!x\KwQ2j!xWXwQ2:Q2hQ1x!xR6}Q23!xR-zQ1|f<!xR~!xR@R!xR%l!xRJz!xR~!xRSlQ!x?Tz!x?[z!x?'|!x?1g039mQ1ZQ22f8Q1sQ29!#G>'!#DVD{O4f8!#DV0S2mO4f!~b-21Q2mf3!y6~!y61!#>$$1O2S2n!y'I21!y'~!y'Sn!u8'@!#9?'!y3J21!#CY%!y3LO;O4!s$'!#R,5JfHO7ei2>2WOpB012>i2?2WM!s2$?i2@2MU!s2$@i2A2A4!s2$Ai2B2LR!s2$B!#FD$n21110!s#$12!s/&i2C1H!sK$C!#Jt$!sQ'0!sQ-122000!sL%i2D2A3!s2$D!sR7!s/%!sR'E2A!#Kt$E!tQ=!sR'F2A1!s2$F!s~EG1d!s1$Gi2H1W!s1$Hi2I2m'!s2$I!s+$3o").
Qed.

  Lemma urelro_frame_out : forall (m m' : mem) W, ArmStmtP.prelro_cells0 m -> munch W m m' -> wout W ->
    ArmStmtP.prelro_cells0 m'.
  Proof.
    intros m m' W UR MU WO a Ha. rewrite <- (UR a Ha). unfold DP.RDriver_iface.PRELRO_LO, DP.RDriver_iface.PRELRO_HI in Ha.
    apply MU. unfold wz. rewrite unsigned_lit by lia. apply outside_of_forall.
    eapply Forall_impl; [| exact WO]. intros [l h] Hl. cbn [fst snd] in *. lia.
  Qed.
End ImgFrame.

Section C2.
  Context {rc : runConstT}.
  #[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
  (** the deflate contract over the zc stream at the trivial trep (                    (a),       ) *)
  (* C1p rider (                   ): DEF's stream is at the zc hooks AND a Z_NULL gzhead (srep_def_zc0P) *)
  Hypothesis DEF : ZdStmt2DP.deflate_stmtP ZcRep0P.srep_def_zc0P (fun _ _ _ _ => True).

  Variables (inb : list Z) (src dst dl dlc : Z) (LB LBx : list block) (L : N -> option block)
            (st : PState) (d : DS) (lo SP sp0 ab : Z) (errv : word) (m0 : mem) (frb : list byte) (B : list N).
  Hypothesis H_SP : SP + 160 = sp0.
  Hypothesis H_ATL : ATOP <= lo.
  Hypothesis H_LO : lo + ZD_STACK_P <= SP.
  Hypothesis H_AL : SP mod 16 = 0.
  Hypothesis H_AB : sp0 <= ab.
  Hypothesis H_AB47 : ab <= 2^47.
  Hypothesis H_INB : Forall (fun b => 0 <= b < 256) inb.
  Hypothesis H_INL : zlength inb < 2^31.
  Hypothesis H_SRC : 0 < src.
  Hypothesis H_DL : 0 <= dl < 2^31.
  Hypothesis H_DST : 0 < dst.
  Hypothesis H_DSTIMG : dst + dl <= AddrP.img_lo \/ AddrP.img_hi <= dst.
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
    ZdRepP.srep_def_h ZRepP.HK_ZC m L (fun _ => None) SP (c2_z x) (c2_s x)
    /\ zs_cursors m SP (src + c2_in_pos x) ai (dst + zlength (c2_out x)) ao
    /\ rw_cells psegs m dst [CB (length (c2_out x)) (to_bytes (c2_out x))]
    /\ (exists junk, rw_cells psegs m (dst + zlength (c2_out x)) [CB (Z.to_nat (dl - zlength (c2_out x))) junk])
    /\ mem_inv psegs m /\ stk psegs m lo SP /\ ArmStmtP.prelro_cells0 m
    /\ bytes_at psegs m src (to_bytes inb)
    /\ rw_cells psegs m (SP + 112) [CB 48 frb]
    /\ wr_at psegs m SP 112
    /\ rw_cells psegs m dlc [C8 (Z_to_bv 64 0)]
    /\ RHEAP st LBx m /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d /\ rw_cells psegs m RERRNO [C4 errv] /\ rauxv_ok m ab
    /\ rpres LB sp0 (ZcStmtDP.zcX dst dl dlc 0) m0 m
    (* E7.0f (deflate_stmtP r12): the header progress against the zc stream's record (gzhead 0); init gives it
       (hdrp_LM), each deflate call keeps it *)
    /\ DeflateHdrpDef.HDRP (hd_lookup (zt_heads DslZlib.zt_init) 0) (c2_s x).

  (** the refills, from the bookkeeping: the call's input is the rest of the source, its room the rest of dl, and the
      flush is Z_FINISH (sourceLen fits one refill) *)
  Lemma c2_refill : forall x, c2_book x ->
    c2_in_pos x + c2_ai x = zlength inb /\ c2_ao x = dl - zlength (c2_out x) /\ c2_lf x = 0 /\ c2_sl x = 0
    /\ c2_fl x = Z_FINISH /\ 0 <= c2_ai x /\ 0 <= c2_ao x.
  Proof.
    ltac2:(KReplay.run1z (kr_t_ZcC2LoopP ()) [] "#&-Ip%1p%2p%3p%4p'2g03:Gg03;Zf0O1g00=aS10g00XlS11g00J_S12g03<nS13f1O1O2Q10Q11Q!s=$>DS14!s=5?\S15!s=+g00HjS16g004IS17g00YHS18Q18Q!s{%Q!sk,!s]&g02dAS19Q17p,3inbO2S1:O3!t4/A5S1;!tK5BNS1<!s=-6Q17Q!t<&9Q17g03CbS1=!sI'!si+!s[&p,2dl!t8$g01A2S1>!sj'!sP$Q12O3!s8'<!s8+!t;&!sR+4!sR45!sR-g03E2S1?!s?$7!u4+f0O2S1@g00WRS1Af!wP$NS1Bg0011S1CQ!s%7g001VS1DO1O1S1EO1S1FO1S1GO1!s$+2O2i201bpB0120S1HQ!uw&3O2!s$1!vR13f2O1g03ESS1If2!vG%!wN'6!vl%FbS1J!sN&2dS1K!v`$!w3%Q1=!s\%O2!s[1H1S1Lf2!vB+!s@,I@S1M!s@8JOS1N!t7&K^S1O!x~-Q!tm,!s5%J!tF+!s$+f!sR+3f3!yM0Q14f4!s825!s8-!yZ/3f4!zp%!sE&!sN+!z]/Q1;!sw4<!sw:!vF'!sD&!s_+!sV&!zN,!yu-!sK$!zI24!zI<!sR35!sR0!zD%H!tQ'!y$9!vD'5!vD45!vD:5!vD%!sE&!sN+!vD3!sw3<!sw:!vD'!sD&!s_+!sV&!vD:5!vD45!vD<!sR35!sR0!vD-5!vD5!t}13f6O1Q1If6!uj1!sG%J!sD%!|53!sR$!|50Q1L!sQ%!s;1M!s;7N!s;%!{y3!tO&!s5%J!t2+!s$+!{y,4f7!xI48!xI:8!xI%!sE&!sN+!xI38!xI48!xI@!sD&!s_+!sV&!xI:8!xI48!xI<!sR35!sR0!xI-8!xI:!v0'9!v0:9!v0%!sE&!sN+!v039!v049!v0@!sD&!s_+!sV&!v0:9!v049!v0<!sR35!sR0!v0-9!v03!t{13f:!{Q%:!uh1!sG%J!sD%!{Q3!sR$!{Q4:!{Q7!s;6N!s;%!{Q3!tO&!s5%J!t2+!{Q65f;!x5:<!x5%<!x5'<!x59<!x54<!x5@!sD&!s_+!sV&!x5:<!x54<!x5<!sR35!sR0!x5-<!x5A!ut$=!ut%=!ut'=!ut9=!ut4=!ut@!sD&!s_+!sV&!ut:=!ut4=!ut<!sR35!sR0!ut-=!ut1!ty13f>!{%%>O!{%8>!{%7!sR$!{%4>!{%7!s;6N!s;%!{%3!tO&!s5%J!t2+!{%0!wy1?!wy%?!wy'?!wy9@!wy4@!wy@!sD&!s_+!sV&!wy:@!wy4@!wy<!sR35!sR0!wy-@!wy6!uE'A!uE4A!uE@!sD&!s_+!sV&!uE:A!uE4A!uE<!sR35!sR0!uE-A!uE/!z>3B!z>%B!z>9B!z>7B!z>8B!z>7!s;6N!s;%!z>3B!z>1BO!#6A;;fC!wJ4D!wJ@!sD&;!s/'!sV&!wJ:D!wJ4D!wJ<!sR35!sR0!wJ-D!wJ4!u1'E!u1@!sD&;!s/'!sV&!u1:E!u14E!u1<!sR35!sR0!u1-E!u1,!yS3F!yS%F!yS9F!yS7F!yS8F!yS7!s;6N!s;%!yS3F!yS1F!yS=<fG!w6@H!w6'!s/&<!s/%!w6:H!w64H!w6<!sR35!sR0!w6-H!w6;!tu-I!tu'!s/&<!s/%!tu:I!tu4I!tu<!sR35!sR0!tu-I!tu'!y'3J!y'%J!y'9J!y'7J!y'8J!y'7!s;6N!s;%!y'3J!y'1JO!#:pA!t['K!vz'!s/&<!s/%!vz:L!vz4L!vz<!sR35!sR0!vz-L!vz0!t<-M!t<4M!t<<!sR35!sR0!t<-M!t<%!x63N!x6%N!x69N!x67N!x68N!x67!s;6N!s;%!x63N!x61N!x67!vA-O!vA4O!vA<P!vA4P!vA9P!vA-!sf-Q!sf4Q!sf9QO1!ua0!w#$R!w#%R!w#9R!w#7R!w#8R!w#7!s;6N!s;%!w#3R!w#1R!w#@4fS!uk4S!uk9TO1O3g036Sg02iPS1P!u<&UO1O2S1!vJ$1!#dh$1gS1RQ1QO1O2g03M2S1SQ1BQ1CQ!#b<&TQ1Bg00ZBS1UQ!s%,!sG'!s$'S1VO2S1WQ1A!uG$TO2S1X!uU'VO2!s?%g00YeS1YQ1T!s<$S1ZO2pB1000S1[!s/'\!s^'!sl$]g02PDS1^g03MZS1_!sc%f1O3pB0000i212HapB0121S1`Q1]Q1^!si'!t-+pB1!sF$ag03N>p,2SP!ua$GO1S1bO2S1c!sZ%!sA$!wa,b!s1'g00Wn!s^&!sV$dO2S1e!t++!u1$fQ1S!tn$BQ!vN0!vl&gO1S1hO1S1iO1S1jO2S1kQ!vG,j!vG'Q!vB&!sH$l!vB,m!s/'n!u]'!v,%j!v,,!v#'o!v#1l!v#3pg03No!uG/qg00K=S1r!y{'b!yw$S1sO1!s9%!sT&8g03OPQ1bg03Om!si/tO2Q1dO2O3!tw'ug03PJ!sJ/v!uY'!s4$w!{|$e!s:$d!s:$!ud,xg03Q1!sb/y!sN$!tf$!~v%!s4%d!wk&d!s?$!sg,zg03QX!sg/{Q1s!uU't!uU$!sR'|g03R>!sR/}!sR-d!y,%!sT+~!se$7!tA$7p,4H_DL!~>+!#:T$2S20Q1A!#3S%!s6$1O2S2!u/$20Q2!}?&Q1RQ!}\+d!~f$1!~^$!sJ$f:g01n8S23g03RdS24g03SJS25!vb'O2Q1weO1S26!tP+f5O2S27Q1Af5!sK&S28f>Q23Q24Q!sc&T!sc%XeS29O1S2:Q1mfBQ!s3%;Q1[Q17g026PS2<g020TS2=O1g0270S2>Q!s3'nS2?Q17f!uT$@g028jS2AQ17!sE$9HS2Bg029lS2C!s;':WS2Dg02;6S2EQ2Eg02;VS2Fg02<6S2GQ!sQ&Q2DQ!sG$Q!sB%ZS2H!tc%>oS2I!vS$!uR$Jg037ZS2Kg02=ES2L!sA$DO2S2MO4g02>OS2NO7S2Og00;MS2PQ2EO1Q2OO8g02?R!tA,FO2S2Qg02@4f0f2Q23g01mXS2Rg01o4S2SO2Q16Q2Rg02@ff0f2O2Q2SO3dg02AR!td%f1O3O4S2Ti224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!}~$5!sr$@!xC&1!}z05f0!yQ0k!yQ%fEO2i267__arith!s{$6i277__sat52!s7$7i28!s7%49!s7$8i292H0!s2$9i2:2H5!tO$:i2;2H4!s2$;f1f0O2n20010!s#$12!s/&i2<1a!sc$<i2=1r!s1$=i2>1q!s1$>i2?2H3!s2$?i2@2H!tV%@i2A2H1!s2$A!tK'B1H!s1$Bi2C!ts&8!s7$C!ty'D!uC&!t~%Di2E!s7&!sp%E!uZ'F4cst!t[%F!|{'9!#;V-O2S2UeQ2Ug01m;S2VQ14fV!#<H$2Q2R!|>$Rf0O2S2W!xb%Q!sK%W!sK&f0O3Q2R!sB0Y!sB/!#>H'2R!|3$!s-%g03SkS2Xg03THS2YQ15fZO1O2Q!s2+n!w+'20000Q14!s;5S2ZQ1KQ1:Q13!se%S2[!#>c'!t?'1K!sx&Q2ZO2!t+:2O3O2i2G2EI!yt$Gf1!uJ0X!uJ&S2\!{Q$!vd$!#zh$!sL&!y4%S2]!sF&6Q17f!{m$S2^!#66%2_!s>&1f0O3S2`!sd,!{E$S2a!sd$S2b!sX%Q2b!sX&3f2O3S2c!s>%g01oT!t@%f1!zP0!s-%0i2H1m!zu$Hi2I1n!s1$IS2d!u/&2_!u]$H!s+$IS2ef!w%'!}r&S2f!#8K&!s='O3S2gQ2X!wj&[!wv%RQ!y1,!sA'\!#7i$!y10!sB'^!sB+!y15!sG$_!xU5h!xU,_!zv$!#D7'K!sX&Q2hO2!x5+J2LT!uP$J!x5,!tN']!y>%i!x59X!vs%!sC&Af!#3|,S2jQ1A!sF&!sU+!sG$!w{&k!w{'kQ1A!wx$!sa&g03U[!wu?!wp%!wk'l!wk'j!wk1mf0!vB,f1!tp$!s7,O2Q1WQ1\Q1`Q1aQ1cQ1fQ1kQ1nQ1oQ1pQ1qQ1uQ1vQ1xQ1yQ1zQ1{Q1|Q1}Q!#=g8!#=B/!ws+Y!wS,n!wS6nO1Q2Y!wS+!#=_&Q26Q28Q2:Q1mQ2;Q1[p-0!wE'!s%,g0204S2nQ2=g021@S2og021lS2p!sD%2US2q!s1%3>S2rQ!s%-g023]S2sO1O1S2tO1S2uO1S2vO1S2wO2Q!sk'4<S2x!s1&e!s-%5F!#E}$2S2yQ!t0$Q2vO!{Z$z!s^%!s<'uO2S2{!s:1tO2S2|!s4'sO2S2}O3S2~O3O3O3g025dS3!yo$<Q2=O1O3Q!#?%,PS31Q17Q!s+5!#?A$6O2S32f6g028LS33Q17O1O4f3!sF&4O2S34O4f1!sc'!sI%f6!sG&5O2S35O4O4!s9+2O2S36O4Q!#@:%Q2B!#?]6Q!#?t8Q2H!tm$JQ2KQ!#?U%CQ1g!v`$37O4Q2NO7Q!#?M'!t&W!#@n$!#Ji1!s%hi!#N{-!s$OS38O2g03V;S39!un'EO2S3:!ui&S3;!ula!sz%GO2S3<g02=hS3=Q2J!vpfg038AS3>!y7$>!t;-!#N`%2S3?Q3<O3Q3:O3Q3=!xG-!sF&@!xGh!yK$3?!vP+A!suc!wR,!$82$!#Q%'3B!u-%C!u-g3@Q39g03Vb!z]-TO2g000S!yk%3!uJ+D!t9'g03WES3E!t#7f8O6O8!s$/Q2QQ2TpB212!#DQ$!#Dc$!#EX$5i2K4__x2!s4$Ki2L4__x3!s4$Li2M4__x!sP%Mi2N4__x!#FD$Ni2O4__x6!s4$Oi2P4__p!#H1$P!#7,7!#H@%4O2S3FQ1AQ38f3O2S3G!#?u%7!#Z,/8Q18f4f8O2f5O2f3O3Q27!#RF$f8O2Q1Af6Q1lO2f=!#I8'!s+G125!s+$K!s+$L!s+$M!s+$N!s+$O!s+$Pf0!#:=8u!#:=5uO!#:=/Q14fuO1p,2dlp,3src!sK'!sf%Q1:f5fEfJfefqp,5H_SRC!s-$INLO>!wc$6!#H>$!#Hl$!#I<$!#J[$!#JUB!sR$<!s+$=!s+$!sv%?!s+$@!s+$!#J4%!s+$B!s+$C!t6-D!s+$E!tN-J!sP%!v-9^!{s%H!v12^!v11e!u,$J!#@q&ig02NkS3IO3!#?F~!#?F'15flO1!u',l!x36!sG$!s,$!#?NE!{>02nQ2=Q2o!#=U&|!s/'x!s+$!#>9'rQ2s!vL%JO3Q2}O3S3KO3Q!#=Z$!sk2!sb+|O3S3L!s=&3J!s^&M!s^+!#>:&O3S3N!#>?&!#=I&6!#=T33!s624Q34O!s$$!#=K`!#6%$hO2S3OQ!#9TjQ!#9O-3?Q3OO3Q2!ur$=Q!#9/3g03WiS3P!u4VMQ3=g03XMS3QQ!#7=%?!#6x,R!tuBQ!sl&!tj'!ut+O7S3S!#7'D!#6{$!#6s$!#6k$Q!#68/!#Nm$!#MF$3T!#5y/3!#6P$Uf1O2f!#jF-f2Q1K!sE%!{Q-f2f2!{G+!#5qFS3V!#O-$s!#4o$!s,$:Q15fsO1fHfcO!#4Z$!#4`~!#4`M!~S0^O1Q!#4I7!#PB&!#4M0n01!#MT$20101f0O!#XJ$!#5V$!tv%G!tR%!#Pv1!#Op+YO!#Vo+Y!#Q'33W!#42+!sP$S3X!tl2YO1Q3W!th2G!#67&\Q!#62$!y+%!#Pp']!s=&rQ2^O1!#Pi%3Y!s7$`O!#Qe'a!sM$S3Z!#Pb%3Z!sH$c!sY'g03Y0!#UX@Q1y!t`$Qi2R1x!s1$RS3!#5f&3Y!yJ$Q!s+$RS3\Q2f!t1$gO1!#q2/[!#US%!wq,!s8,!x-+4f\!#7[-\!#7[05!sD%!{x$]O2f7!s]22O3g02Q<S3^!sz0]!sz/]!sz3]!sa&O2f2f0O1O2i2S2B!{1%Sf0O1Q3]!#:R~!#:R+4fk!ty/k!ty3k!ty,!#:FX!#P~&3LQ2}O3!#:$C{O3Q2~!#9o5!#9l2!s+%4f2Q!#Pe+1!#P1%3O2S3_!#9da3:!#6c/S3`!#9\n!#7k$:!#9\9!#Ke^:!sr3!#:K93RQ3`O7!#I5F!#904S3a!xe0!#8~31O2f4!#8{%!#6/,f3Q1Kf4f5!y},f6!#8w8!#8}?bf0Q15fr!#8}$r!#8}%4frO1fEfbffO!#8s$!#Fa~!#FaO!~8'!t:-!t9%11!t<'!#8E3!#ha%!#7e-5!#hs&!#7]+!#9G%1!#9G1!st%!#K#,1I!#j@$!~J'V!~J1M!#j^&!|K$ceQ3cQ2VQ1;!#jQ'!#da0!sA$!#h+&!#jl4;!#eR&!#jl>!#:q&<!#ej&!s2'!#i\2;!s;5S3d!$'y4!sm$!uL-!#ji-!t#$Q3dO2!t3:!#eZ%T2E!#N]$T!#ji/;!#m5'S3e!#e=$2dQ!#hN$;!#9P%f1O3S3!#hN'!s='O3S3!#hN'<!#9Z$Q!#hN5<!#8y$!#hN7<!#dX$!#hN<<f`!vA5h!vA5`!vA2!v9%`O1Q3h!#C:-!#hR5<!#NG&!#hR%2lQ!#fY'!si$!#fY-!s7$!#fY~!#fY2!u^2o!u^%S3j!ua2oO!#ff^!s%0!#:d2!#NA'!s%/wO1S3kO1S3lO1S3mO1S3n!xq%!s\-3n!s7,!#O903m!wt$!sS0lO2!s1'kO2!#f&$!#;z3!#;x8!#ez37O2f:!#<3,3Q!#eh0!sQ-9!sQ2:Q32O4!s/%!t+:8!sY55O4f2!sQ6:!sQ5!s2'!#PIF!#]P+!sH<!#chg!#e`$EO1S3!yz$S3p!#QBO!#ala!#Qd2p!#?-s!t00<!um-F!ue%qO3!#c<+!uz'r!tP&C!#@Xmr!#BY's!sugq!su+t!sug<!su+u!#g,e!#n9i!#gy-UQ!#gl$!#D>3!#fQ8<!#fQ2!#fYH!#DJ4!s+$N!s+$Oi2U4__x!#A7$Ui2V4__x8!s4$Vi2W4__x!#Bo$Wi2X5__x1!#yI$X!s+$P!#7%D1Af0Q1lO2Q!#fa';!#OJ$3FQ!#Ei-5f=O2f6O2f4!#8_+!s@$;f<O2!sD$8O3!#gg%>O2S3vQ!s%%!#g6$!s9$wQ3wfE!#g2O!s+;!#gJHU!s+$V!s+$W!s+$X!s+$!#gb4!#;F1v!}N%x!#>%3vO!#go1;!s9$15!s,%4!s,%3fvO1p,3dst!#h,&:!sd'3x!t:$f4fEfJfPfZfffjfnfrp,5H_DST!#h>&OF!y@$!#h6~!#h6h!vZ2_!#>z&y!vZ2_O!#h@=3iQ!#h;~!#h;0<fmO!$Kz5m!#Cd7!sQ$!s,$!#hER!#fl4!#fW/2!#T<24!#=V,!s2-!#?6$!#T@cr!#fs|r!#fs>Q!#e5Y!#c\$;ftO1!wi,tO!$X/&Q1<ftO1fHfX!#cf~!#cf_!{Z%!{o8!#KZ&!{s1!#cfE!va%!#cf:<!$;W,<!$;B53z!{]5Z!}g'{!tv2ZO1Q3z!tr2T!}g'e!}g%3[Q3\Q3fQ1rQ3!#a|0;!#`v'!v/,!s8,!vD+;!#a$%!te2]!te'|!sf/!#a5&S3}O2f<!sj22O3Q!#b+/;!#gs$!t&3^!t&'~!t&/^O!#b94Y2B!#<`$Y!#b9$}!#4P~!#4P+;!#ue%!u-2l!#4P2<!sN%!#4DB3aQ!#[<$<!#m4$!sv's!|]-;fsO1fEfWf[!#[F~!#[FYY!#[FA!{}4!#Y;%!{;/<!$?y'!{3+!#[F9!st%!#[F-J!#Zh$!wW3W!wW3L!#[8&3O2S40eQ4!#\40XO!#\4,XO!#\41X!|+58!#nI%Q1I!#nz%!$_g3Y!th7Y!th,!sQ+L!#^?'!s;-M!s;7N!s;%!$_g2!tO&!s5%J!t2+!$_g+1!u`,ZO1Q!$H#,1M!#mX6J!#mX%!u32\!vu5\!v9:!~V$I!#34$!v95]O1Q!#3G$!u{-]!u{7!s;6N!s;%!u{3]!u{1]!u{44!tN,^O1Q!#3k-L!#8K$2O3g03YQ!s:$2!s+$!sF$!$LU&YoQ2Vf0Q12O!%Bh$ZMQ1O!#_Z2OO3i2Z1z!{1$ZQ2!#s}$OO2Q1Mf`O1f4O6!uB,`!uB&S41eQ41g02B1S42!vk0a!vk%a!vk9a!wq7a!wq'S4!w+1a!u_&S44!w/0!s>,5!w20a!tn+6!w50!t/$S47!w8,!s8&8O2S49O2S4:O2S4;O2S4<!#^s~1!vJ0o!vJ%o!vJ+!#DDF!#^3'3K!#\_1S4=!$+J7_O4S4>!#D%`@Q3=!$%9%!#pL%!#D43!#CuD2MQ3@!#Cj%!$<t&!#C]N!u{,!vd$f1!$$z$0!~E/8f1f2!$8Z$!#OQ:f0Q1:Q1I!#N$,fKO4!tD$!#D0~!#D0N42Q43Q4<!zI~!zI'J!zF$3j!z=I!yz-!yjE3R!#I9+R!xX_0Q1K!xG%O3S4?!xn13O2!x[@!#S6%Q1J!xY$G!xY~!xY[4Q4;!xY~!xY'L!#3y$2!xYC!xS-2@!$8B`M!#}\04@!y$+4@!y$CS4A!xq0!~E+f!u;%!xb/S4Bf0Q1L!xQ$FO!st%!xQ~!xQT5Q4:!xQ~!xQ'M!xQG4AQ!vM%M!vM$J!vM~!vM[6Q49!vM~!vM'N!vM%O!#5SE!#<L9!#YZ&!|5f!#XG'S4C!|5,C!#67H!#6-0!#xY$!|:%f!#5u7f0Q1OQ1N!xp$EO!sx%!xp~!xpT7Q48!xp~!#DM+oO1!#_wK1!#yl4z!$6&22|Q3M!#xa7S4D!#xdC35f5!#`T,!s2-S4Ef5!#a815Q3_O!#x~436!sk3!s\3!$IGgM!#DD+!#=J$3oO2S4FQ37!#DO5!#a]b7!$IR$!$[p$=Q4F!t0J!#s#d2KQ3O!t<4O!#qX`Q!yn2!#@e&Q18Q3Uf5!$Hy&1Q12f6O2S4GQ4GQ3F!#o;X!$6p$!#mz3!#G1+fK!#m^$O!}Y%!#d:~!#d:O!~`~!~`%J!~`S!}|A!|r,6!}1/!#ki&!~;:!}y5!s+%_!sW;f5Q4E!}yp3CQ3p!}nvpQ3qO3Q!$$2S!$#]D!$#0-!}Dr!#K>/!$R}/!#zm%3!$AX027!}P_3xQ!#x'%!#x]$!#Kw0fZf^fb!}N~!}NV!#95$!s$%i2[2FL!s>$[i2\2LF!tZ$\i2]2AO!s2$]!tf21!%-C-^2S!wR%^i2_2AI!s2$_!sX=!t8$]!s+$_i2`2ZO!s2$`i2a3B!$$P%!%?@$S!sk?0!u[$012Y!sLCi2b2B!#gl$b!sR+1!sR;c2B!$ih$c!sREd2B!zQ%d!sREe2B!{'%e!sREf2B!$kf$f!sREg2B!$lH$g!sREh2B!$l-$h!sRC!s+$Ro").
Qed.

  (** where a client byte of [LB] lies: the caller's frames, the image's client statics, a caller block *)
  Lemma rcr_where : forall A n a, rclient_range LB sp0 A n -> A <= a < A + n ->
    sp0 <= a \/ (AddrP.seg2_lo <= a < AddrP.img_hi) \/ (exists b, In b LB /\ blk_addr b <= a < blk_addr b + blk_size b).
  Proof.
    intros A n a H Ha. destruct H as [H|[H|(b & Hb & H1 & H2)]]; [left; lia| right; left; lia| right; right; exists b; split; [exact Hb| lia]].
  Qed.

  (** what every window of a call's footprint satisfies: outside the image, below ab, a write that keeps the heap, and
      apart from the frame's rest [SP + 112, sp0) *)
  Definition c2P (iv : Z * Z) : Prop :=
    (snd iv <= AddrP.img_lo \/ AddrP.img_hi <= fst iv) /\ snd iv <= ab /\ rclient_write_ok LBx iv
    /\ (SP + 160 <= fst iv \/ snd iv <= SP + 112).

  (** the footprint of a deflate call on the stream at [SP] writing the rest of dst from [dst + k] *)
  Lemma c2_win : forall (m : mem) (ids : list N) (k cap : Z),
    RHEAP st LBx m -> 0 <= k -> cap = dl - k -> k <= dl ->
    Forall c2P ((SP, SP + ZSTRM_SIZE) :: blk_ivls L ids ++ [(dst + k, dst + k + cap)] ++ [(lo, SP)]).
  Proof.
    intros m ids k cap HP K0 EC KD. subst cap.
    pose proof (@ATOP_lo rc) as AL.
    assert (SPB : AddrP.img_hi < ATOP /\ ATOP <= lo /\ lo + 16384 <= SP /\ SP + 160 = sp0 /\ sp0 <= ab).
    { pose proof H_LO as X. unfold ZD_STACK_P in X. clear - AL X H_ATL H_SP H_AB. lia. }
    clear AL. unfold c2P, rclient_write_ok. constructor; [| apply Forall_app; split; [| apply Forall_app; split]].
    - cbn [fst snd]. unfold ZSTRM_SIZE. clear - SPB. split; [right; lia|]. split; [lia|]. split; [left; lia| right; lia].
    - apply Forall_blk_ivls. intros b blk _ Hb. cbn [fst snd].
      destruct (H_BLK b blk Hb) as [IX _].
      pose proof (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blk HP IX) as (_ & _ & _ & R4 & R5).
      split; [exact R5|]. split; [clear - R4 SPB; lia|].
      split; [right; right; exists blk; split; [exact IX| split; apply Z.le_refl]| right; clear - R4 SPB; lia].
    - constructor; [| constructor]. cbn [fst snd].
      pose proof H_DSTIMG as DI. pose proof H_DSTAB as DA. pose proof c2_rdst as RD.
      destruct RD as [X|[(X1 & X2 & X3 & X4 & X5 & X6)|(b & Hb & X1 & X2)]].
      + clear - X DI DA SPB K0 KD. split; [lia|]. split; [lia|]. split; [left; lia| left; lia].
      + clear - X1 X2 X3 X5 X6 DI DA SPB K0 KD. split; [lia|]. split; [lia|]. split; [right; left; lia| right; lia].
      + pose proof (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HP (H_SUB b Hb)) as (_ & _ & _ & R4 & _).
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
    destruct MM as (SR & CUR & OPRE & (junk & OROOM) & MI & ST & UR & INB & FRR & WRS & DLC & HP & ALLOCINJ & ERR & AUX & PR & HD).
    pose proof (@ATOP_lo rc) as AL.
    assert (SPB : AddrP.img_hi < ATOP /\ ATOP <= lo /\ lo + 16384 <= SP /\ SP + 160 = sp0 /\ sp0 <= ab /\ ab <= 2^47).
    { pose proof H_LO as X. unfold ZD_STACK_P in X. clear - AL X H_ATL H_SP H_AB H_AB47. lia. }
    assert (ZO : 0 <= zlength (c2_out x)) by (clear - x; unfold zlength; lia).
    assert (ZOL : zlength (c2_out x) <= dl) by (clear - B5 B6 B7; lia).
    assert (WF : Forall c2P [(SP + 8, SP + 12); (SP + 32, SP + 36)]).
    { unfold c2P, rclient_write_ok. constructor; [| constructor; [| constructor]]; cbn [fst snd]; clear - SPB;
        (split; [right; lia|]; split; [lia|]; split; [left; lia| right; lia]). }
    assert (WOUT : wout [(SP + 8, SP + 12); (SP + 32, SP + 36)])
      by (eapply Forall_impl; [| exact WF]; intros iv (P1 & _); exact P1).
    destruct CUR as (CNI & CAI & CNO & CAO).
    assert (CNI' : rw_cells psegs m' (SP + AddrP.o_z_stream__next_in) [C8 (Z_to_bv 64 (src + c2_in_pos x))]).
    { eapply rw_cells_transport; [exact CNI| exact MU| exact WM|]. cbn [disjoint_from cells_size csize].
      repeat split; clear - SPB; lia. }
    assert (CNO' : rw_cells psegs m' (SP + AddrP.o_z_stream__next_out) [C8 (Z_to_bv 64 (dst + zlength (c2_out x)))]).
    { eapply rw_cells_transport; [exact CNO| exact MU| exact WM|]. cbn [disjoint_from cells_size csize].
      repeat split; clear - SPB; lia. }
    assert (SR' : ZdRepP.srep_def_h ZRepP.HK_ZC m' L (fun _ => None) SP (c2_z x) (c2_s x)).
    { apply (ZdLawsHkP.curf_hkP ZRepP.HK_ZC m m' L (fun _ => None) SP (c2_z x) (c2_s x) ltac:(cbv; discriminate) SR).
      - intros a HA. apply MU.
        assert (AR : 0 <= a < 2^47 /\ ~ (SP + 8 <= a < SP + 12) /\ ~ (SP + 32 <= a < SP + 36)).
        { destruct HA as [[HS HC]|(b & blk & _ & Hb & Hr)].
          - unfold LibRepP.fp_strm in HS. unfold ZRepLawsP.cur_ivlP in HC.
            match type of HS with _ <= _ < _ + ?c => assert (E112 : c = 112) by reflexivity; rewrite E112 in HS end.
            clear - HS HC SPB. lia.
          - destruct (H_BLK b blk Hb) as [IX _].
            pose proof (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blk HP IX) as (R1 & _ & _ & R4 & _).
            clear - Hr R1 R4 SPB. lia. }
        rewrite wa_unsigned by (clear - AR; lia). cbn [outside]. clear - AR. tauto.
      - exists (Z_to_bv 64 (src + c2_in_pos x)), (Z_to_bv 64 ai'), (Z_to_bv 64 (dst + zlength (c2_out x))), (Z_to_bv 64 ao').
        unfold ZRepLawsP.zs_curwP. split; [exact CNI'|]. split; [exact AI'|]. split; [exact CNO'| exact AO']. }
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
    { eapply DP.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
      eapply Forall_impl; [| exact WF]. intros iv (_ & _ & P3 & _). exact P3. }
    assert (AUX' : rauxv_ok m' ab).
    { eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
      eapply Forall_impl; [| exact WF]. intros [l h] (P1 & P2 & _ & _). cbn [fst snd] in *. unfold RAUXV_CELL.
      split; [exact P2| clear - P1; lia]. }
    assert (UR' : ArmStmtP.prelro_cells0 m') by exact (urelro_frame_out m m' _ UR MU WOUT).
    assert (ALLOCINJ' : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d) by exact (allocinj_cells_frame_out m m' _ d ALLOCINJ MU WM WOUT).
    assert (ERR' : rw_cells psegs m' RERRNO [C4 errv]).
    { eapply rw_cells_img_frame; [exact ERR| exact MU| exact WM| exact WOUT| unfold RERRNO; lia| unfold RERRNO; cbn; lia]. }
    assert (PR' : rpres LB sp0 (ZcStmtDP.zcX dst dl dlc 0) m0 m').
    { eapply rpres_trans; [exact PR|]. eapply rpres_weaken; [exact R| apply Z.le_refl| intros b Hb; exact Hb| intros a []]. }
    unfold c2_mem. split; [exact SR'|].
    split; [unfold zs_cursors; split; [exact CNI'|]; split; [exact AI'|]; split; [exact CNO'| exact AO']|].
    split; [exact OPRE'|]. split; [exists junk; exact OROOM'|].
    split; [exact MI'|]. split; [exact ST'|]. split; [exact UR'|]. split; [exact INB'|]. split; [exact FRR'|].
    split; [exact WRS'|]. split; [exact DLC'|]. split; [exact HP'|]. split; [exact ALLOCINJ'|]. split; [exact ERR'|].
    split; [exact AUX'| split; [exact PR'| exact HD]].
  Qed.

  (** E7.0c's input clause at a pass's call: from the byte below next_in to the source's end, the bytes are the
      caller's, so apart from the stream and its blocks *)
  Lemma c2_in_apart : forall (m : mem) (ids : list N) a, RHEAP st LBx m -> src - 1 <= a < src + zlength inb ->
    ~ fp_strm SP a /\ ~ fp_blks L ids a.
  Proof.
    intros m ids a HP Ha.
    pose proof (@ATOP_lo rc) as AL.
    assert (SPB : AddrP.img_hi < ATOP /\ ATOP <= lo /\ lo + 16384 <= SP /\ SP + 160 = sp0).
    { pose proof H_LO as X. unfold ZD_STACK_P in X. clear - AL X H_ATL H_SP. lia. }
    pose proof H_RSRC as RS. split.
    - unfold fp_strm. intros HS.
      match type of HS with _ <= _ < _ + ?c => assert (E112 : c = 112) by reflexivity; rewrite E112 in HS end.
      destruct RS as [X|[(X1 & X2 & _)|(b & Hb & X1 & X2)]].
      + clear - X Ha HS SPB. lia.
      + clear - X1 X2 Ha HS SPB. lia.
      + pose proof (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HP (H_SUB b Hb)) as (_ & _ & _ & R4 & _).
        clear - X1 X2 Ha HS R4 SPB. lia.
    - intros (b & blk & _ & Hb & Hr). destruct (H_BLK b blk Hb) as [IX NIN].
      pose proof (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blk HP IX) as (_ & _ & _ & R4 & R5).
      destruct RS as [X|[(X1 & X2 & _)|(b' & Hb' & X1 & X2)]].
      + clear - X Ha Hr R4 SPB. lia.
      + clear - X1 X2 Ha Hr R5. lia.
      + assert (NE : blk_id b' <> blk_id blk).
        { intros E. apply NIN.
          rewrite <- (nodup_map_eq blk_id LBx b' blk (DP.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) (H_SUB b' Hb') IX E).
          exact Hb'. }
        pose proof (DP.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP (H_SUB b' Hb') IX NE) as DJ.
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
                    F (Z_to_bv 64 P_DEFLATE) fc None m (seg_rom psegs)).
  Proof.
    intros Q x m F fc ra gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 BK MM WB RAE FRM K.
    pose proof (@ATOP_lo rc) as AL.
    destruct (c2_refill x BK) as (RI & RO & RLF & RSL & RFL & AI0 & AO0).
    pose proof BK as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10).
    destruct MM as (SR & CUR & OPRE & (junk & OROOM) & MI & ST & UR & INB & FRR & WRS & DLC & HP & ALLOCINJ & ERR & AUX & PR & HD).
    pose proof (srep_zc_nohdr _ _ _ _ _ _ SR HD) as (G0 & N1 & N2 & N3 & N4).
    assert (SPB : AddrP.img_hi < ATOP /\ ATOP <= lo /\ lo + 16384 <= SP /\ SP + 160 = sp0 /\ sp0 <= ab /\ ab <= 2^47).
    { pose proof H_LO as X. unfold ZD_STACK_P in X. clear - AL X H_ATL H_SP H_AB H_AB47. lia. }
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
    { intros b Hb. pose proof (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HP (H_SUB b Hb)) as (_ & _ & _ & R & _). exact R. }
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
      pose proof (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blk HP IX) as (_ & _ & _ & R4 & _). clear - R4 SPB. lia. }
    assert (PVIMG : SP + 112 <= AddrP.img_lo \/ AddrP.img_hi <= SP) by (right; clear - SPB; lia).
    assert (CUR' : zs_cursors m SP (src + c2_in_pos x) (zlength cin) (dst + zlength (c2_out x)) (c2_ao x))
      by (rewrite LCIN; exact CUR).
    assert (OROOM' : rw_cells psegs m (dst + zlength (c2_out x)) [CB (Z.to_nat (c2_ao x)) junk]) by (rewrite RO; exact OROOM).
    assert (OCAP : 0 <= c2_ao x < 2^31) by (rewrite RO; clear - ZO ZOL H_DL; lia).
    assert (OIMG : dst + zlength (c2_out x) + c2_ao x <= AddrP.img_lo \/ AddrP.img_hi <= dst + zlength (c2_out x))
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
        pose proof (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blk HP IX) as (_ & _ & _ & R4 & R5).
        pose proof H_RDST as RD. destruct RD as [X|[(X1 & X2 & _)|(b' & Hb' & X1 & X2)]].
        + clear - X Hd Hr R4 SPB. lia.
        + clear - X1 X2 Hd Hr R5. lia.
        + assert (NE : blk_id b' <> blk_id blk).
          { intros E. apply NIN.
            rewrite <- (nodup_map_eq blk_id LBx b' blk (DP.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) (H_SUB b' Hb') IX E).
            exact Hb'. }
          pose proof (DP.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP (H_SUB b' Hb') IX NE) as DJ.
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
    (* E7.0f: HDRP at the stream's record (gzhead 0); the NUL / extra_len premise is vacuous; r12b's munch frame holds
       at the trivial trep *)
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
    { eapply DP.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU0| exact WM|].
      eapply Forall_impl; [| exact WALL]. intros iv (_ & _ & P3 & _). exact P3. }
    assert (AUX' : rauxv_ok m' ab).
    { eapply rauxv_ok_frame; [exact AUX| exact MU0| exact WM|].
      eapply Forall_impl; [| exact WALL]. intros [l h] (P1 & P2 & _ & _). cbn [fst snd] in *. unfold RAUXV_CELL.
      split; [exact P2| clear - P1; lia]. }
    assert (FRR' : rw_cells psegs m' (SP + 112) [CB 48 frb]).
    { eapply rw_cells_transport; [exact FRR| exact MU0| exact WM|]. apply Forall_disjoint.
      eapply Forall_impl; [| exact WALL]. intros [l h] (_ & _ & _ & P4). cbn [fst snd cells_size csize] in *. clear - P4. lia. }
    assert (UR' : ArmStmtP.prelro_cells0 m') by exact (urelro_frame_out m m' W0 UR MU0 WOUT).
    assert (ALLOCINJ' : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d) by exact (allocinj_cells_frame_out m m' W0 d ALLOCINJ MU0 WM WOUT).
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
    assert (PR' : rpres LB sp0 (ZcStmtDP.zcX dst dl dlc 0) m0 m').
    { eapply rpres_trans; [exact PR|]. eapply rpres_weaken; [exact R1| apply Z.le_refl| intros b Hb; exact Hb|].
      intros a Xa. unfold XO in Xa. unfold ZcStmtDP.zcX. left. clear - Xa ZO. lia. }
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

  (** what follows a pass: the loop head for the next state on Z_OK, the exit (+0xe8, a0 = the code) otherwise *)
  Definition c2_K (Q : machine_state -> Prop) (y : c2st) (F : bvmap 5 word) (gp tp s5 s6 s7 s8 s9 s10 s11 : word) : Prop :=
    forall (m' : mem) (fc' : bv 32) (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      c2_book y -> c2_mem y (c2_avail_in y) (c2_avail_out y) m' -> frm0 fc' -> -2^31 <= c2_err y < 2^31 ->
      (c2_err y = Z_OK ->
       evt psegs Q (MS (mkR ra' (Z_to_bv 64 SP) gp tp t0' t1' t2' (Z_to_bv 64 dlc) (Z_to_bv 64 dst)
                            a0' a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 (c2_sourceLen y)) (Z_to_bv 64 (c2_left y)) (Z_to_bv 64 C2_MAX)
                            s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                       F (Z_to_bv 64 (addr! (AddrP.f_compress2_z + 0x100))) fc' None m' (seg_rom psegs)))
      /\ (c2_err y <> Z_OK ->
          evt psegs Q (MS (mkR ra' (Z_to_bv 64 SP) gp tp t0' t1' t2' (Z_to_bv 64 dlc) (Z_to_bv 64 dst)
                               (Z_to_bv 64 (c2_err y)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 (c2_sourceLen y))
                               (Z_to_bv 64 (c2_left y)) (Z_to_bv 64 C2_MAX) s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                          F (Z_to_bv 64 (addr! (AddrP.f_compress2_z + 0x10c))) fc' None m' (seg_rom psegs))).

  (** call site 1 (+0x80: seqz a1,s1 ; slli ; mv a0,sp ; jal deflate), the refills done, then +0x90's branch *)
  Lemma c2_site1 : forall (Q : machine_state -> Prop) (x : c2st) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    c2_book x -> c2_mem x (c2_ai x) (c2_ao x) m -> ZArmsD.dslp_window_bad (c2_s x) = false -> frm0 fc -> c2_K Q (compress2_body inb x) F gp tp s5 s6 s7 s8 s9 s10 s11 ->
    evt psegs Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 dst) a0 a1 a2 a3 a4 a5 a6 a7
                         (Z_to_bv 64 (c2_sl x)) (Z_to_bv 64 (c2_lf x)) (Z_to_bv 64 C2_MAX) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrP.f_compress2_z + 0xa4))) fc None m (seg_rom psegs)).
  Proof.
    intros Q x m F fc ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 BK MM WB FRM KS.
    destruct (c2_refill x BK) as (_ & _ & ELF & ESL & EFL & _).
    pose proof (c2_y_regs inb x) as (YL & YS). rewrite ELF in YL. rewrite ESL in YS.
    rewrite ESL, ELF. pose proof MM as (_ & _ & _ & _ & MI & _).
    (* seqz a1,s1 ; slli a1,a1,2 ; mv a0,sp ; jal deflate *)
    zstep. zstep. zstep. zstep.
    replace (Z.b2z (0 <? 1) ≪ 2) with (c2_fl x) by (rewrite EFL; reflexivity).
    refine (c2_call Q x m F fc (Z_to_bv 64 (symaddr ((SymR2P.s_compress2_z + 0xb4)%Z))) gp tp t0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 dst) a2 a3 a4 a5 a6 a7
              (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 C2_MAX) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 BK MM WB _ FRM _).
    { rewrite unsigned_lit by lia. reflexivity. }
    intros m' fc' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' BK' MM' FRM' RC.
    set (y := compress2_body inb x) in *.
    destruct (KS m' fc' (Z_to_bv 64 (symaddr ((SymR2P.s_compress2_z + 0xb4)%Z))) t0' t1' t2' (Z_to_bv 64 (c2_err y)) a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
                 BK' MM' FRM' RC) as [KOK KEX].
    rewrite YL, YS in KOK, KEX.
    pose proof MM' as (_ & _ & _ & _ & MI' & _).
    (* +0x90: beqz a0, +0xdc ; +0x94: j +0xe8 *)
    ret_pc_lits. zstep.
    rewrite (bv_eqb_lit0 (c2_err y)) by lia.
    destruct (Z.eqb_spec (c2_err y) 0) as [E|E].
    - cbv beta iota. exact (KOK E).
    - zstep. exact (KEX E).
  Qed.

  (** call site 2 (+0xc8: seqz a1,s1 ; slli ; mv a0,sp ; jal deflate, after the input refill), then +0xd8's branch *)
  Lemma c2_site2 : forall (Q : machine_state -> Prop) (x : c2st) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    c2_book x -> c2_mem x (c2_ai x) (c2_ao x) m -> ZArmsD.dslp_window_bad (c2_s x) = false -> frm0 fc -> c2_K Q (compress2_body inb x) F gp tp s5 s6 s7 s8 s9 s10 s11 ->
    evt psegs Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 dst) a0 a1 a2 a3 a4 a5 a6 a7
                         (Z_to_bv 64 (c2_sl x)) (Z_to_bv 64 (c2_lf x)) (Z_to_bv 64 C2_MAX) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrP.f_compress2_z + 0xec))) fc None m (seg_rom psegs)).
  Proof.
    intros Q x m F fc ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 BK MM WB FRM KS.
    destruct (c2_refill x BK) as (_ & _ & ELF & ESL & EFL & _).
    pose proof (c2_y_regs inb x) as (YL & YS). rewrite ELF in YL. rewrite ESL in YS.
    rewrite ESL, ELF. pose proof MM as (_ & _ & _ & _ & MI & _).
    (* seqz a1,s1 ; slli a1,a1,2 ; mv a0,sp ; jal deflate *)
    zstep. zstep. zstep. zstep.
    replace (Z.b2z (0 <? 1) ≪ 2) with (c2_fl x) by (rewrite EFL; reflexivity).
    refine (c2_call Q x m F fc (Z_to_bv 64 (symaddr ((SymR2P.s_compress2_z + 0xfc)%Z))) gp tp t0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 dst) a2 a3 a4 a5 a6 a7
              (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 C2_MAX) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 BK MM WB _ FRM _).
    { rewrite unsigned_lit by lia. reflexivity. }
    intros m' fc' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' BK' MM' FRM' RC.
    set (y := compress2_body inb x) in *.
    destruct (KS m' fc' (Z_to_bv 64 (symaddr ((SymR2P.s_compress2_z + 0xfc)%Z))) t0' t1' t2' (Z_to_bv 64 (c2_err y)) a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
                 BK' MM' FRM' RC) as [KOK KEX].
    rewrite YL, YS in KOK, KEX.
    pose proof MM' as (_ & _ & _ & _ & MI' & _).
    (* +0xd8: bnez a0, +0xe8 *)
    ret_pc_lits. zstep.
    rewrite (bv_eqb_lit0 (c2_err y)) by lia.
    destruct (Z.eqb_spec (c2_err y) 0) as [E|E].
    - cbv beta iota. exact (KOK E).
    - cbv beta iota. exact (KEX E).
  Qed.

  (** the input refill (+0xb4: avail_in = min(sourceLen, MAX) ; sourceLen -= it), then call site 2 *)
  Lemma c2_rin : forall (Q : machine_state -> Prop) (x : c2st) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    c2_book x -> c2_mem x (c2_avail_in x) (c2_ao x) m -> ZArmsD.dslp_window_bad (c2_s x) = false -> frm0 fc -> c2_avail_in x = 0 ->
    c2_K Q (compress2_body inb x) F gp tp s5 s6 s7 s8 s9 s10 s11 ->
    evt psegs Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 dst) a0 a1 a2 a3 a4 a5 a6 a7
                         (Z_to_bv 64 (c2_sourceLen x)) (Z_to_bv 64 (c2_lf x)) (Z_to_bv 64 C2_MAX) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrP.f_compress2_z + 0xd8))) fc None m (seg_rom psegs)).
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
    (* mv a0,s1 ; bltu s1,s2,+0xc0 *)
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

  (** the output refill (+0x98: avail_out = min(left, MAX) ; left -= it), then +0xac's check of avail_in: call site 1, or
      the input refill *)
  Lemma c2_rout : forall (Q : machine_state -> Prop) (x : c2st) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    c2_book x -> c2_mem x (c2_avail_in x) (c2_avail_out x) m -> ZArmsD.dslp_window_bad (c2_s x) = false -> frm0 fc -> c2_avail_out x = 0 ->
    c2_K Q (compress2_body inb x) F gp tp s5 s6 s7 s8 s9 s10 s11 ->
    evt psegs Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 dst) a0 a1 a2 a3 a4 a5 a6 a7
                         (Z_to_bv 64 (c2_sourceLen x)) (Z_to_bv 64 (c2_left x)) (Z_to_bv 64 C2_MAX) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrP.f_compress2_z + 0xbc))) fc None m (seg_rom psegs)).
  Proof.
    intros Q x m F fc ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 BK MM WB FRM AO0 KS.
    pose proof BK as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & _).
    destruct (c2_ao_z x BK AO0) as (EAO & ELF).
    assert (ZO : 0 <= zlength (c2_out x)) by (clear; unfold zlength; lia).
    assert (LR : 0 <= c2_left x <= C2_MAX) by (pose proof H_DL; unfold C2_MAX; lia).
    assert (AIR : 0 <= c2_avail_in x < 2^32) by (pose proof H_INL; lia).
    pose proof MM as (_ & (CNI & CAI & CNO & CAO) & _ & _ & MI & ST & _).
    pose proof (munch_refl [(SP + 8, SP + 12); (SP + 32, SP + 36)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* mv a0,s4 ; bltu s4,s2,+0xa4 *)
    zstep. zstep.
    rewrite (bv_ltu_lits (c2_left x) C2_MAX) by (unfold C2_MAX in *; lia).
    destruct (Z.ltb_spec (c2_left x) C2_MAX) as [LT|GE].
    - (* sw a0,32(sp) ; sub s4,s4,a0 ; lw a0,8(sp) ; bnez a0,+0x80 *)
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

  (** one pass from the loop head (+0xdc: lw avail_out ; bnez ; +0x78: lw avail_in ; beqz): the refills the cursors need,
      then call site 1 or 2 *)
  Lemma c2_pass : forall (Q : machine_state -> Prop) (x : c2st) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    c2_book x -> c2_mem x (c2_avail_in x) (c2_avail_out x) m -> ZArmsD.dslp_window_bad (c2_s x) = false -> frm0 fc ->
    c2_K Q (compress2_body inb x) F gp tp s5 s6 s7 s8 s9 s10 s11 ->
    evt psegs Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 dst) a0 a1 a2 a3 a4 a5 a6 a7
                         (Z_to_bv 64 (c2_sourceLen x)) (Z_to_bv 64 (c2_left x)) (Z_to_bv 64 C2_MAX) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrP.f_compress2_z + 0x100))) fc None m (seg_rom psegs)).
  Proof.
    intros Q x m F fc ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 BK MM WB FRM KS.
    pose proof BK as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & _).
    assert (ZO : 0 <= zlength (c2_out x)) by (clear; unfold zlength; lia).
    assert (AOR : 0 <= c2_avail_out x < 2^32) by (pose proof H_DL; lia).
    assert (AIR : 0 <= c2_avail_in x < 2^32) by (pose proof H_INL; lia).
    pose proof MM as (_ & (CNI & CAI & CNO & CAO) & _ & _ & MI & ST & _).
    (* lw a0,32(sp) ; bnez a0,+0x78 *)
    zstep. zstep.
    rewrite (sx32_eqb0 (c2_avail_out x)) by exact AOR.
    destruct (Z.eqb_spec (c2_avail_out x) 0) as [AO0|AON].
    - (* +0xe4: j +0x98 *)
      cbv beta iota delta [negb]. zstep.
      exact (c2_rout Q x m F fc ra gp tp t0 t1 t2 (sx32 (Z_to_bv 64 (c2_avail_out x))) a1 a2 a3 a4 a5 a6 a7
                     s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 BK MM WB FRM AO0 KS).
    - cbv beta iota delta [negb]. destruct (c2_ao_nz x AON) as (EAO & ELF).
      (* +0x78: lw a0,8(sp) ; beqz a0,+0xb4 *)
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

  (** the loop's exit (+0xe8, a0 = the code) for the final state *)
  Definition c2_X (Q : machine_state -> Prop) (y : c2st) (F : bvmap 5 word) (gp tp s5 s6 s7 s8 s9 s10 s11 : word) : Prop :=
    forall (m' : mem) (fc' : bv 32) (ra' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      c2_book y -> c2_mem y (c2_avail_in y) (c2_avail_out y) m' -> frm0 fc' -> -2^31 <= c2_err y < 2^31 -> c2_err y <> Z_OK ->
      evt psegs Q (MS (mkR ra' (Z_to_bv 64 SP) gp tp t0' t1' t2' (Z_to_bv 64 dlc) (Z_to_bv 64 dst)
                           (Z_to_bv 64 (c2_err y)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 (c2_sourceLen y))
                           (Z_to_bv 64 (c2_left y)) (Z_to_bv 64 C2_MAX) s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      F (Z_to_bv 64 (addr! (AddrP.f_compress2_z + 0x10c))) fc' None m' (seg_rom psegs)).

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
                    F (Z_to_bv 64 (addr! (AddrP.f_compress2_z + 0x100))) fc None m (seg_rom psegs)).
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

  (** the loop as compress2 enters it: at the output refill (+0x98), the output cursor empty *)
  Lemma c2_loop0 : forall (n : nat) (Q : machine_state -> Prop) (x : c2st) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    c2M x < Z.of_nat n -> ZLogCompress.CI B dl x -> DeflateDeqCore.HWL (c2_s x) -> c2_book x -> c2_mem x (c2_avail_in x) (c2_avail_out x) m -> frm0 fc ->
    c2_avail_out x = 0 ->
    c2_X Q (compress2_loop n inb x) F gp tp s5 s6 s7 s8 s9 s10 s11 ->
    evt psegs Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 dst) a0 a1 a2 a3 a4 a5 a6 a7
                         (Z_to_bv 64 (c2_sourceLen x)) (Z_to_bv 64 (c2_left x)) (Z_to_bv 64 C2_MAX) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrP.f_compress2_z + 0xbc))) fc None m (seg_rom psegs)).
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
