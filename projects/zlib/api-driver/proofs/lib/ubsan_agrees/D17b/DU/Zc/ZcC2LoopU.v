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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RDriver_iface.   (* PRELRO_LO / PRELRO_HI: the      re-point of U_RELRO_LO / U_RELRO_HI *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import SymAddrR2.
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.   (* the build's address table: qualified names only, never Import *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZRepU.   (* hook_kind, HK_ZC, gzh_addr: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdRepU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require ZdDeqU.   (* srep_def_h: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require DeflateDeq.   (* dcoreq: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZcStmtDU.   (* zcX: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zc Require ZcModel.   (* deflate_gm_null: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zc Require ZcRep0U.   (* srep_def_zc0, DEF's stream (C1 rider): qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Malloc_ifaceP.   (* rw_cells_app: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdLawsU ZdLawsHkU.   (* zs_cur, cur_ivl, curf_hk: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec Require ZLogCompress ZArmsFacts12.   (* CI, c2_body_CI, bytesZ: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require DeflateInv DeflInvCore RefDeflateRel RefDeflatePost.   (* DI, dcore_entry: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZArmsD.   (* dslp_window_bad: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zc Require ZcProgU.   (* core_prog: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require DeflateDeqCore.   (* HWL: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zc Require ZcHwlU.   (* HWL_pres_deflate_m: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require DeflateHdrpDef DeflInitLib.   (* E7.0f: HDRP, sLM: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.   (* addr! *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.   (* br_t / br_f *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZdStmtDU ZdStmt2DU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ZcC2LoopU () := KReplay.lz_vm "#%?RI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX?0C99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees6Malloc<!s,%Blocks5block!t:>Z00I:!t:U8ZlibSpec6zmodel6ZIface5zstrm!syi<DeflateState=d!s3%_state!t/i8GzHeader9gz_h!s0$00C;!t#U4D17b2DU2Zd6ZdRepU:srep_def_hC<!sw]3Tr22Sp5ZRepU5HK_ZCK!yoC2C!v9f>!wB&HdrpDef4HDRP!{925Logic2ex!{1/!s@-3and00!t[W!vh+DeqU4DEQs!w[i<!w['0_hz!w]mhk_za!suqf!sul6hk_hdr!v_i;dsk_ranges4!sxi9dsk_legal!svi7dsk_sym!z5]9ZdRdiDef!sr%rdi!{^:q!{CY!#5<?9ds_gzhead!#:F=Z01C!}#8not!t`xstatus!t%t;EXTRA_STATE!t't:NAME!t&z=COMMENT!u1{HCRC!t&%I!#>DU2E18DSLayout7ds_ptrs!#:upat!#6>n8z!s{$hzC!ucb6p_strmC56Stdlib6ZArith6BinInt1Z2lt!sB<6modulo!}+@2!t$>e!sB<3add!sC=pow!#D}F1!w4mgzh_addr!zuW!sx$3D6U4DS6u<ds6u_scalar!~|u:set!#5b%!tye;!ty$array!txh9TreeM!s0$tree_len!#@2i:!#<Q+!#;XkizesU!#=Fmbytes!yVkwindowA!sue:!su$prev!sslhead!thmendA!wLi=!wL$locks_hz!szi6dsk_wr!y=napart!#C]minv!}rg:!#3l%Deq4DREL!#DY\8ZdHzNewU4HZ14!#5Xtds!yK$ing!t&t>!t&,_out!t-x!z_$_star!t-u;ds_str!t'y<ds_looka!#9sZ!#Qw/6dcell!#;gt=ds_high_water!tud7deq_gze!#]O;4prod!#Lbh4Prog3blk!#[ms5c!#\n$!#3/q6dcoreq!#Op8or!#OpvMIN_MATCH!t%t?ds_match_length!#3cxrev!t-~!u7&!~^y=!u6'!t3$!t,g!#dL%7arr_len!yDuds!#B#%!t%t7!v'&!t#x!#6_Z!z=E!#:z%buf!|Nxdyn_ltree_fc!t/~ree_dl!t/|d!u8~!u8$d!u8{=ds_bl_!u6{!t,/!u4v;!t,%count!|f{p!t#t8ds_dep!#7wh!#<K,5!sH$!t}t<ds_hash_size!#3kwlit_buf!t-x;ds_sym_nex!y9vL_CODES!t#uD!t#z8B!u%{8ds_leve!~Dh!#v5&InvHash6hc!#Qlj!u&09ds_w!{>l!}A-:prev!sM%!#my77f_equalK!#JC@1!uhtC!#=j0!~2y7ds_wr!#68u9ds_metho!#@{t=ds_last_flush!z$zbits!t%zmask!#7Cw!#G5$!y?y8ds_ins_!w6u!#:S'!w9x!t++!w<x=!#<_'hif!#:StB!#O\'available!#3mwmax_chain!#QuzA!t3&lazy!#Pql!t10!#^]%ategy!xVxgood!u2z=ds_nice!t,z:!#B7%end!t&xopt!#U9w=!$&g%ic!t,x:!|l'e!#88xinser!$,uxbi!#U=w;!t%%valid!}Wyelf_bl!#7/x!#;E%!t,w;!#^]&!t'{head!t'xB!#Dt1!t2w7!#6y$!$,]<3eqb!#k'<bool!$K+-!$9%11!$CEC!sH=!t&%1!$/&<eqb_eq!sf=list02I4!sf&9micromega:ZM!s1';!s{%!vh$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!t5K4!sO67EnvRing3Pol!wX/!$2t53!vBN1!wbB1I!sFA!wV76VarMap1t!tX8!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!w6C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!xh8!t|34K!t|L1!y6>5PExpr!{bF3Op2!xm?!uO$!t8F1!vY<8B!u#&C!zN@CZ!sT$Checker_sound!sXA=!sX0C!y><4find!#5O73an!#VRv:GZIP!$Bbl!$Ud-h_extra!#C+wgzindex!#7m;4la!#FYh!uG+=!uG+!#EQj!$Uu17hstr_ok!u+p8gzh_name!s|p;gzh_commentK!#~M:1!s@<2!#=4A2!#_]76eq_!#5-4!sB%5False!$Y:94True!#?59!sB%!$Oq89!s{$_ind!$G{V3Lib5Frame3ivl!$KJV7Dsl!wD$D!{]$6d!$`D%!$c\]8ProgDeps4bptrI8!tcYZlib2zt00!sg_4zobj!uCY!v7'5VmRep>!uP$inj_!$3%[!$;r&5DUImg5pseg!snf:PAEF_BLOCK!sse8!ss$EXT!zJ[4Step8rw!vD%I!{8[Cells4cell00K!skf4C!$n,?7Z_to_bv!t9g2C!};e9d_sched3!ssj!zz$_n!uUg1!t`W4!t]$Prelim7z!#`z\6Common3Dsl8DslBytes4byte!ssf!vJ%!w=$_ext!w?f5d_cfgI!#Li?0C!sE;6!vE&!sF13Nat3sub!x9g5!tJ<3app!sC,5Lists7ListDef3map!#:H`5munch!sjbwmono!$Kx`c9ZcC2LoopU4wout!$ZW^!st08Img!tt$B!#5_&_img_frame!#KEH3!#J}D3!#V[<of_natC!y9`:!u-%size!#Xp9x01!$DBf7!#Ev%4c2st00!wKl2C27c2_bo!#Fjh!tu'9c2_in_pos!s|o;c2!#py$_in!s~o<c2_sourceLe!t#t!u#%!$QIi!t#'7c2_left!~9l6c2_outI!#4}96Forall!$k<b!t?-5c2_ai!suqo!#ci<sub!t:plf!supsl!supf!$2Zg!$IZ%8Z_FINISH!v|34Znat5Nat2Z9is_nonneg!wI<>pow_po!sND:pow!sJ'!#8,49SatDivModCZ_mod!sP&!s{C7div_mo!$nv=mul!sC=div!sC<=mod!uN$bound!sMAneg!sM25!uL$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#Aq;:comparison00!v9=!sL%!$rN=ltb!#4jn6C2_MAX!#=/<ltb_lt!#>AH5!#dIE6!#>eD7!smF3!sJF5!t9E4!wP=eqb_neq!t6F7!#Xs78!#Z4$_r!#F1;4negb!~zn:Z_NO_FLUSH".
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
  ltac2:(KReplay.run1z (kr_t_ZcC2LoopU ()) [] "#4G0p%1p%2p%3p%4p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1O1S14!s/'5O1O1g002;S16Q10Q11Q!sD'pB1000g002]Q16g003;!s;-4IS17g004gg006:S18g007[g0094g00:ES19f5f4Q!sL$;TS1:Q17O1pB!u%%;f3f2f1O7g00<6f1f2O2g00=NS1<Q18Q!sv$=hS1=g00>CS1>f4f0O2Q!s7$?IS1?g00@\S1@Q19!u;$AkS1A!s3'C:S1B!s3$f8f7Q1;f6f5f0O9!sg%DJS1Cf4O1!s5%E\S1D!s5,FlS1Ef4!so$H:S1Ff4f5O2!s$,i203ds'pB0120!sZ%IFS1G!ud%I`S1H!se&K;S1IO3!sJ%KYS1JQ!sM'L2S1K!sM&MMS1LO3!tO$Q!sJ'Q!sE+NjS1M!sE=PFS1N!sE%!sB4QeS1OO3O1!u2'f1!v~$=Q1>f6!vq&Q1?Q!vg&Q!vb&Q!v]':f9Q1;f8f7!v]&Q1Cf6!tY&D!s0+E!s0%Ff6f7!vI/!t8&7f1!t8D;f:Q1;f9f8f1!t8+7!t8+!s0'E!s0%Ff7f8!t62!uq%Hf8O1Q!w=&!v10!s>$!w-8!s@$M!s@<!v|5!s=$!vw10Q1>f9f3!u_D>f=Q1;f<f;f4!u_+:!u_+!s0'E!s0%Ff:f;!u_2!t&=?f>Q1;f=f<f5!t&+;!t&+!s0'E!s0%Ff;f<!va8<O!va9!s>$!va8!s@$M!s@<!va5!s=$!va4!uQ=Af@Q1;f?f>f7O9Q1<!sn$7Q1<g00SAS1PQ1P!s=+g00TKS1Q!su<EfDQ1;fCfBf;f2f1f0O<i212gh!~6$1O2i221p!s3$!~R$31S!s3$!v2%Cf?!vt+!s0'E!s0%Ff?f@!vt8@!vt:@!vt<@!vt<@!vt9@!vt4!#7[$f0!vJ%Q!vE1Q!v@>GfFQ1;fEfDf=!v@'!v:'!v5'!sxQHfGQ1;fFfEf>f3!sx7!vz&C!vz+!s0'E!s0%FfCfD!vz8D!vz:D!vz<D!vz<D!vz9D!vz>!uwIJfIQ1;fHfGf@f5!uw1!sgHKfJQ1;fIfHfAf6f2!sg,!vX&G!vX+!s0'E!s0%FfGfH!vX8H!vX:H!vX<H!vX<H!vX9HO!zT@!uf=MfLQ1;fKfJfCf8f4f0O<!u`&J!u`+!s0'E!s0%FfJfK!u`0CfK!sS+!s0'E!s0%FfKfL!v36L!v3:L!v3<L!v3<L!v39LO!#5W6CfM!tz+N!tz+!s0$FfNfO!tz-DfO!sG+!s0$FfOfP!uA4P!uA:P!uA<P!uA<P!uA9P!uA8DfQ!tn+R!tn%RfS!tn&g00U\S1R!xi3fWfUfBfTO6!u;+g00VnS1Sf>O1fU!#B,&X5S1TQ1IfB!uf-g00XQS1UfBg00Y1S1VQ14O1S1WO2Q!#Bi+YOS1Xg00YkS1Y!sR$ZHS1ZQ1VQ12Q!#GQ$S1[Q1Vg00ZeS1\!s>$\!sA&!s$$2S1]O2Q1ZQ!sO$Q15!s;%^!uU'[JS1_Q1;Q1HfMO1f:!tL'\\S1`fWfBf>g00]kS1afMf:O2O4!sG%_GS1b!sG$M!sZ'`US1c!y1&g00amS1d!s5,c>S1e!s5,dLS1f!s5,e\S1gfWf>!su,fkS1h!s91h8S1i!s91iES1j!s91jRS1k!}U+VfMfBf>O5!sC%kfS1lfW!s;&!uC&m3S1m!xB$>fMO4g00nCS1n!sK&3!yG'!s$?!{50T!{5:T!{5<T!{5<T!{59T!{559Q!zi6YfWfDfV!zi-Q1SfAO1fX!tn&!z_$E!u80UfEQ!zM/Q1XQ1YfEQ!ye%!yU%Q!yP+PO1f=!sO&`fZfEfAQ1afPf=!yF&Q1b!s=$P!sK&c!}D%=Q1d!s0+e!s0+f!s0+gfZfA!s\+h!s40i!s40j!s40!xl,YfPfEfA!xl$Q1lfZ!s6&!td%mfXfE!s^$4Q1n!sA&!x]SSfBO1fY!vl/F!vl2F!vl7F!vl:QO1f>!vl+[fFfBQ1afQf>!vl-[fFfQ!vl+!#4r&d!s0+e!s0+f!s0+gf[fB!s\+h!s40i!s40j!s40!vl,ZfQfFfB!vl+[!s6&!vl'YfF!s^$!vl$!sA%3!vjPHfXO!|I9!s>$!|I8!s@$M!s@<!|I5!s=$!#8X3!x;'DO1f[!x;/I!x;2I!x;7I!x;:TO1fA!x;+^fIfEQ1afTfA!x;-^fIfT!x;+T!x;+!s0'e!s0+f!s0+gf^fE!s\+h!s40i!s40j!s40!x;,]fTfIfE!x;+^!s6&!x;'\fI!s^$!x;$!sA%!x;K!vV$J!vV2J!vV7J!vV:UO1fB!vV+_fJfFQ1afUfB!vV-_fJ!#<Z%Q1cfU!vV+!s0'e!s0+f!s0+gf_fF!s\+h!s40i!s40j!s40!vV,^fUfJfF!vV+_!s6&!vV']fJ!s^$!vV$!sA%3!vTH!{i'\!{i:\!{i<\!{i<\!{i9\!{i8!w}$L!w}2M!w}7M!w}:XO1fE!w}+bfMfIQ1afXfE!w}-bfM!#9s'c!}D%!w}$!s0'e!s0+f!s0+gfbfI!s\+h!s40i!s40j!s40!w},afXfMfI!w}+b!s6&!w}'`fM!s^$!w}$!sA%!w}OUfN!vG7N!vG:YO1fF!vG+cfNfJQ1afYfF!vG-cfN!#9N'cfY!vG+!s0'e!s0+f!s0+gfcfJ!s\+h!s40i!s40j!s40!vG,bfYfNfJ!vG+c!s6&!vG'afN!s^$!vG$!sA%3!vELHf`!{D:`!{D<`!{D<`!{D9`O!#8/<UfP!wn7Q!wn:\O1f!sO'`fffQfMQ1af\fI!wn-ffQf\!wn+\!wn+!s0'e!s0+f!s0+gfffM!s\+h!s40i!s40j!s40!wn,ef\fQfM!wn+f!s6&!wn'dfQ!s^$!wn$!sA%!wnG!v,$R!v,:]O1fJ!v,+gfRfNQ1af]fJ!v,-gfRf]!v,+]!v,+!s0'e!s0+f!s0+gfgfN!s\+h!s40i!s40j!s40!v,,ff]fRfN!v,+g!s6&!v,'efR!s^$!v,$!sA%3!v'D!zs'd!zs:d!zs<d!zs<d!zs9d!zs8!wT$T!wT:`O1!#Ld%Q1`fjfUfQQ1af`fM!wT-jfUf`!wT+`!wT+!s0'e!s0+f!s0+gfjfQ!s\+h!s40i!s40j!s40!wT,if`fUfQ!wT+j!s6&!wT'hfU!s^$!wT$!sA%!wTE!un'aO1fN!un+kfVfRQ1afafN!un-kfVfa!un+a!un+!s0'e!s0+f!s0+gfkfR!s\+h!s40i!s40j!s40!un,jfafVfR!un+k!s6&!un'ifV!s^$!un$!sA%3!ulB!zB'h!zB:h!zB<h!zB<h!zB9h!zB8!w='cO1!#Mx'`fnfYfUQ1afdfQ!w=-nfYfd!w=+d!w=+!s0'e!s0+f!s0+gfnfU!s\+h!s40i!s40j!s40!w=,mfdfYfU!w=+n!s6&!w='lfY!s^$!w=$!sA%!w=Ag00oQS1ofkfe!s7&10eS1p!s7+!vT%g011mS1qfk!wd+!s=&3IS1rfl!s=&!#b&$!s]$Xg014iS1sfkO1g016IS1tfkO1!#7#+Ig017fS1u!s=+g019DS1v!t6%!sL%t!sg&:LS1w!sP%g01;kS1x!tt%!uJ2!ya,l!ya:l!ya<l!ya<l!ya9l!ya5aQ1ofmfg!t[&pfnfh!tg0qfn!vd0Q1rfo!v_6Q1s!sP%tfn!vU0Q1u!s8-v!sK%!vK'!s3$w!sF'x!tL%!vA5g01=4S1yQ!s%~!s%J7Q17O2S1z!s-&{!s-&|!s-&}!s-&~!s-%20!s-&1!s-&2!s-&3!s-&4!s-&5!s-&6!s-&!t6&28!s-&9!s-&:!s-&;!s-&<!s-&=!s-&>!s-&?!s-&@!s-&A!s-&B!s-&C!s-&D!s-&E!s-&F!s-&G!s-&H!s-&I!s-&J!s-&K!s-&L!s-&M!s-&N!s-&O!s-&Pg01=TS2QO2S2RQ16Q2QO1O2S2S!s3/T!s3/U!s3/Vg01>aS2WO2S2Xg01@:S2YfiO1Q2YfoO1!|A$g01APS2Z!~%%AjS2[g01CES2\!sJ$2Q1XQ!s:$DfS2]!s:%S2^O2!~{+FFS2_fjO1Q2_fpO1!{F/2^!sM+GfS2`!sM%`!sM3!#40,IES2a!s1%JXS2bfi!tT$!s:$Q2b!tO%!~L&!|f$!sT'L3S2c!sT1c!sT=MLS2d!sT1d!sT=NeS2e!sT1e!sT=PES2f!sT1f!sT=QfS2g!sT1g!sT=SGS2h!sT1h!sT=ThS2i!sT1i!sT=VIS2j!sT1j!sT=WhS2k!sT1k!sT=YGS2l!sT1l!sT=ZdS2m!sT1m!sT,!sQ0\=S2n!sQ1n!sQ'!#5i0!#5s/g01]WS2o!#:>$^lS2pfoO1!xt&Q!y2&4!{&$oQ1IQ1w!s?%b!s,'!sF0!#8&%Y!s0+q!tR%!y>&Q!yT&!sV&g01`JS2q!s['!s0%g01ajS2r!s`?!t}%cGS2s!yk&Q!z%&!sG0d`S2t!y0&Q!yF&!sG0f9S2u!xM&Q!xc&4!#;:'g01gSS2vf!#:O&O1!#{t$p-0!}k'!s2/=g01hmS2wf0!uz$tfq!s_%2S2xg01jGS2y!s:$2d!s,%c!s,%pfqO1O6g01kbS2zf0Q2xQ!sQ'!sJ&cfkO1O5O2i243InspB0124!#zp&!xM:!y;&1HfpO!#>]8!s>$!#>]7!s@$M!s@<!#>]4!s=$!$7\3GQ2XQ2YfkO1Q2Y!u_$!tS$2Z!#6Q$Q2\frO!#6`'Q2]!s5%S2{!#6[&Q2_fmO1Q2_fs!#6V1{!sH'`!sH%`!sH3!|b1Q2bfl!|2/b!t;%!}34Q2c!sO1c!sO<d!sO1d!sO<e!sO1e!sO<f!sO1f!sO<g!sO1g!sO<h!sO1h!sO<i!sO1i!sO<j!sO1j!sO<k!sO1k!sO<l!sO1l!sO<m!sO1m!sO,!sL/n!sL1n!sL'!|87!|<'!#59$2pfr!}Z%!s,&l!#5Y3!s?$b!s,'!sF0r!s<$!#5Y$!s0$q!tH%!x_&!xu'!sV'2q!sV'!s0&2r!sV@1IQ!#5J$!sB$f!sB4t!xL&!xb'!sB/u!wn&!x+'!#5@+Q2v!tU%!#5;EQ!#56,t!#56'|Q2y!s5$2d!s,%c!s,%pftO1O6Q!#5+$!sL,!sE&cfn!#5+$!#4}Dg01m<S2}Q2X!u$$XQ1yQ2VQ2WQ17f0!s4$!#D$'Q17f1!s9$T!s95S!s95R!s95PQ2Q!s4,OQ17!s4,N!s40M!s40L!s40K!s40J!s40I!s40H!s40G!s40F!s40E!s40D!s40C!s40B!s40A!s40@!s40?!s40>!s40=!s40<!s40;!s40:!s409!s408!s407!s406!s405!s404!s403!s402!s401!s400!s4/1~!s40}!s40|!s40{!s40z!s40!u++f1i251zn2001122000120125125!s:32!s:~!s:$1!s:~!s:~!s:~!s:21!s:~!s:~!s:~!s:ci261b!s?66i271o!s?67!s:_i281c!s?68i291epB0129g01mYS2~!#8`%2~!#8[-2~!#8V-2~!#8Q-2~!#8L-2~!#8G%2~!#8B%2~!#8=%2~!#88%2~!#83%2~!#8-%2~!#8%%2~!#7|%2~!#7w%2~!#7r%2~!#7m%2~!#7h%2~!#7c%2~!#7^%2~!#7Y%2~!#7T%2~!#7O%2~!#7J%2~!#7E%2~!#7@%2~!#7;%2~!#76%2~!#71%2~!#7+%2~!#7#%2~!#6z%2~!#6u%2~!#6p%2~!#6k%2~!#6f%2~!#6a%2~!#6\%2~!#6W%2~!#6R%2~!#6M%2~!#6H%2~!#6C%2~!#6>%2!#6|%Q1KfmO1g01n9S30fm!#?k$r!s/'q!s/%g01o^S31!s='H!s='217S32!s4+2RS33!sK&2y!s=+41S34!s4+5LS35!s4+6gS36!s4+8GS37!sg'p!s=+9aS38!s4+;?S39!s4+<]S3:!tg's!sb'\!sF+><S3;!sF't!s/'u!sO']!sO+?`S3<!s4+AES3=!sK'v!s=+BhS3>!s4+DES3?!s4+EdS3@!sY'!vX&Q2r!sF+GCS3A!s4+H_S3B!s4+J;S3C!s4+KZS3D!s4+M6S3E!s4+NQS3F!s4+OlS3G!t9&1w!s=+QIS3!wk,RfS3I!s4+TES3J!s4+UbS3K!s4+W?S3L!s4+XcS3M!u>'!~#~!~#~!~#~!~#~!~#YsO1Q30fs!x{%r!s/'q!s/&31!s8'H!s8'2!s/'3!s/&2y!s8'4!s/'5!s/'6!s/'7!sS'p!s8'8!s/'9!s/':!t:'s!sS'\!sA';!sA't!s/'u!sJ']!sJ'<!s/'=!sA'v!s8'>!s/'?!s/'@!sJ'!u`'2!ur'3A!s/'B!s/'C!s/'D!s/'E!s/'F!s/'G!s/&1w!s8'!vP+I!s/'J!s/'K!s/'L!s/'M!s/%S3Nf1O6!#O6%!#6g$!wm&O3Q!#MM~!#MM~!#MM~!#MM~!#MM~!#MM~!#MM~7f1f0!#L<2!#MH~!#MH~!#MH~!#MH~!#MH~!#MH~!#MH~!#MH~!#MH&!s:66!s:67!s:r8!#M4$Q2!#B-~!#B-~!#B-~!#B-~!#B-Tn!#B-$n!#>J$r!s/'q!s/&31!s8'H!s8'2!s/'3!s/&2y!s8'4!s/'5!s/'6!s/'7!sS'p!s8'8!s/'9!s/':!t:'s!sS'\!sA';!sA't!s/'u!sJ']!sJ'<!s/'=!sA'v!s8'>!s/'?!s/'@!sJ'!u`'2!ur'3A!s/'B!s/'C!s/'D!s/'E!s/'F!s/'G!s/&!$27%4Q3!vP+I!s/'J!s/'K!s/'L!s/'M!tU'!|A~!|A~!|A~!|A~!|AYt!|A%t!x]%r!s/'q!s/&31!s8'H!s8'2!s/'3!s/&!#nN$O!|A$!s/&5!s/'6!s/'7!sS'p!s8'8!s/'9!s/':!t:'s!sS'\!sA';!sA't!s/'u!sJ']!sJ'<!s/'=!sA'v!s8'>!s/'?!s/'@!sJ'!u`'2!ur'3A!s/'B!s/'C!s/'D!s/'E!s/'F!s/'G!s/&1w!s8'!vP+I!s/'J!s/'K!s/'L!s/'M!s/%S3Of2!#KI'!#4z$!wf'!#KI~!#KI~!#KI~!#KI~!#KI~!#KI~!#KIu!#K;4!#Bo$!s:~1!s:~!s:~!s:~!s:21!s:~!s:~!s:~!s:v!#K#~!#K#~!#K#~!#K#~!#K#~!#K#eo!#<|$o!#>$$r!s/'!$BA$4Q31!s8'H!s8'2!s/'3!s/&2y!s8'4!s/'5!s/'6!s/'7!sS'p!s8'8!s/'9!s/':!t:'s!sS'\!sA';!sA't!s/'u!sJ']!sJ'<!s/'=!sA'v!s8'>!s/'?!s/'@!sJ'!u`'!$DJ%4Q3A!s/'B!s/'C!s/'D!s/'E!s/'F!s/'G!s/&!$FJ$O4Q3!vP+I!s/'J!s/'K!s/'L!s/'M!tU'!|A~!|A~!|A~!|A~!|AYu!|A%u!x]%r!s/'q!s/&31!s8'H!s8'2!s/'3!s/&2y!s8'4!s/'5!s/'6!s/'7!sS'p!s8'8!s/'9!s/':!t:'s!sS'\!sA';!sA't!s/'u!sJ']!sJ'<!s/'=!sA'v!s8'>!s/'?!s/'@!sJ'!u`'2!ur'3A!s/'B!s/'C!s/'D!s/'E!s/'F!s/'G!s/&1w!s8'!vP+I!s/'J!s/'K!s/'L!s/'M!s/%S3Pf3!#oJ+!$P2%!ti%!#K#~!#K#~!#K#~!#K#~!#K#~!#K#~!#K#g!#Jq~!#CY-!s:~!s:~!s:~!s:&1!s:~!s:~!s:~!s:v!#J]~!#J]~!#J]~!#J]~!#J]~!#J]ep!#AB$p!#=^$r!s/'q!s/&31!s8'H!s8'2!s/'3!s/&2y!s8'4!s/'5!s/'6!s/'7!sS'p!s8'8!s/'9!s/':!t:'s!sS'\!sA';!sA't!s/'u!sJ']!sJ'<!s/'=!sA'v!s8'>!s/'?!s/'@!sJ'!u`'2!ur'3A!s/'B!s/'C!s/'D!s/'E!s/'F!s/'G!s/&1w!s8'!vP+I!s/'J!s/'K!s/'L!s/'M!tU'!|A~!|A~!|A~!|A~!|AYv!|A%v!x]%r!s/'q!s/&31!s8'H!s8'2!s/'3!s/&2y!s8'4!s/'5!s/'6!s/'7!sS'p!s8'8!s/'9!s/':!t:'s!sS'\!sA';!sA't!s/'u!sJ']!sJ'<!s/'=!sA'v!s8'>!s/'?!s/'@!sJ'!u`'2!ur'3A!s/'B!s/'C!s/'D!s/'E!s/'F!s/'G!s/&1w!s8'!vP+I!s/'J!s/'K!s/'L!s/'M!s/%S3Qf4!#J]+!~-$!wT'!#J]~!#J]~!#J]~!#J]~!#J]~!#J]~!#J]Y!#JO~!#JO~!#JO~!#JOz1!s:~!s:~!s:~!s:v!#J;~!#J;~!#J;~!#J;~!#J;~!#J;eq!#@x$q!#=<$r!s/'q!s/&31!s8'H!s8'2!s/'3!s/&!%--$O4Q34!s/'5!s/'6!s/'7!sS'p!s8'8!s/'9!s/':!t:'s!sS'\!sA';!sA't!s/'u!sJ']!sJ'<!s/'=!sA'v!s8'>!s/'?!s/'@!sJ'!u`'2!ur'3A!s/'B!s/'C!s/'D!s/'E!s/'F!s/'G!s/&1w!s8'!vP+I!s/'J!s/'K!s/'L!s/'M!tU'!|A~!|A~!|A~!|A~!|AYw!|A%w!x]%r!s/'q!s/&31!s8'H!s8'2!s/'3!s/&2y!s8'4!s/'5!s/'6!s/'7!sS'p!s8'8!s/'9!s/':!t:'s!sS'\!sA';!sA't!s/'u!sJ']!sJ'<!s/'=!sA'v!s8'>!s/'?!s/'@!sJ'!u`'2!ur'3A!s/'B!s/'C!s/'D!s/'E!s/'F!s/'G!s/&1w!s8'!vP+I!s/'J!s/'K!s/'L!s/'M!s/%S3Rf5!$9s+1fqO1!wK'!#J;~!#J;~!#J;~!#J;~!#J;~!#J;~!#J;K!#J,m1!s:~!s:~!s:y1!s:~!s:~!s:~!s:v!#Iq~!#Iq~!#Iq~!#Iq~!#Iq~!#Iqer!#@V$r!#<r$r!s/'!%EM$4Q31!s8'H!s8'2!s/'3!s/&2y!s8'4!s/'5!s/'6!s/'7!sS'p!s8'8!s/'9!s/':!t:'s!sS'\!sA';!sA't!s/'u!sJ']!sJ'<!s/'=!sA'v!s8'>!s/'?!s/'@!sJ'!u`'!%G`%4Q3A!s/'B!s/'C!s/'D!s/'E!s/'F!s/'G!s/&!%IV$O4Q3!vP+I!s/'J!s/'K!s/'L!s/'M!tU'!|A~!|A~!|A~!|A~!|AYx!|A%x!x]%r!s/'q!s/&31!s8'H!s8'2!s/'3!s/&2y!s8'4!s/'5!s/'6!s/'7!sS'p!s8'8!s/'9!s/':!t:'s!sS'\!sA';!sA't!s/'u!sJ']!sJ'<!s/'=!sA'v!s8'>!s/'?!s/'@!sJ'!u`'2!ur'3A!s/'B!s/'C!s/'D!s/'E!s/'F!s/'G!s/&1w!s8'!vP+I!s/'J!s/'K!s/'L!s/'M!s/%S3Sf6!#m-+!}+$!wB'!#Iq~!#Iq~!#Iq~!#Iq~!#Iq~!#Iq~!#Iq=!#Ic~!#Ic~!#Ic~!#IcR1!s:~!s:~!s:~!s:v!#IO~!#IO23NQ2!#@7~!#@7~!#@7~!#@7~!#@7Ty!#@7$y!#<S$r!s/'q!s/&31!s8'H!s8'2!s/'3!s/&2y!s8'4!s/'5!s/'6!s/'7!sS'p!s8'8!s/'9!s/':!t:'s!sS'\!sA';!sA't!s/'u!sJ']!sJ'<!s/'=!sA'v!s8'>!s/'?!s/'@!sJ'!u`'2!ur'3A!s/'B!s/'C!s/'D!s/'E!s/'F!s/'G!s/&1w!s8'!vP+I!s/'J!s/'K!s/'L!s/'M!s/%S3Tf7!#c&+2fsO1!w9'!#@7~!#@7~!#@7~!#@7~!#@7~!#@7~!#@7/!#@%~!#@%~!#@%~!#@%>1!s:~!s:~!s:~!s:v!#?m~!#?m3OQ2!#?m~!#?m~!#?m~!#?m~!#?mTz!#?m$z!#<1$r!s/'q!s/&31!s8'H!s8'2!s/'3!s/&2y!s8'4!s/'5!s/'6!s/'7!sS'p!s8'8!s/'9!s/':!t:'s!sS'\!sA';!sA't!s/'u!sJ']!sJ'<!s/'=!sA'v!s8'>!s/'?!s/'@!sJ'!u`'2!ur'3A!s/'B!s/'C!s/'D!s/'E!s/'F!s/'G!s/&1w!s8'!vP+I!s/'J!s/'K!s/'L!s/'M!s/%S3Uf8!#?m+3ftO1!w0'!#?m~!#?m~!#?m~!#?m~!#?m~!#?m}!#?_~!#?_~!#?_~!#?_&1!s:~!s:~!s:~!s:v!#?K~!#?K3PQ2!#?K~!#?K~!#?K~!#?K~!#?KT{!#?K${!#;g$r!s/'q!s/&31!s8'H!s8'2!s/'3!s/&2y!s8'4!s/'5!s/'6!s/'7!sS'p!s8'8!s/'9!s/':!t:'s!sS'\!sA';!sA't!s/'u!sJ']!sJ'<!s/'=!sA'v!s8'>!s/'?!s/'@!sJ'!u`'2!ur'3A!s/'B!s/'C!s/'D!s/'E!s/'F!s/'G!s/&1w!s8'!vP+I!s/'J!s/'K!s/'L!s/'M!s/%S3Vf9!#?K'!%/+$!w#'!#?K~!#?K~!#?K~!#?K~!#?K~!#?Ko!#?=Y1!s:~!s:~!s:=1!s:~!s:~!s:~!s:v!#?%~!#?%3!#>7$!#?%~!#?%~!#?%~!#?%~!#?%Q|!#?%$|!#;E$r!s/'q!s/&31!s8'H!s8'2!s/'3!s/&2y!s8'4!s/'5!s/'6!s/'7!sS'p!s8'8!s/'9!s/':!t:'s!sS'\!sA';!sA't!s/'u!sJ']!sJ'<!s/'=!sA'v!s8'>!s/'?!s/'@!sJ'!u`'2!ur'3A!s/'B!s/'C!s/'D!s/'E!s/'F!s/'G!s/&1w!s8'!vP+I!s/'J!s/'K!s/'L!s/'M!s/%S3Wf:!#WN+4fvO1!vv'!#?%~!#?%~!#?%~!#?%~!#?%~!#?%a!#>s~!#>s~!#>s^1!s:~!s:~!s:~!s:v!#>_~!#>_3RQ2!#>_~!#>_~!#>_~!#>_~!#>_T}!#>_$}!#:{$r!s/'q!s/&31!s8'H!s8'2!s/'3!s/&2y!s8'4!s/'5!s/'6!s/'7!sS'p!s8'8!s/'9!s/':!t:'s!sS'\!sA';!sA't!s/'u!sJ']!sJ'<!s/'=!sA'v!s8'>!s/'?!s/'@!sJ'!u`'2!ur'3A!s/'B!s/'C!s/'D!s/'E!s/'F!s/'G!s/&1w!s8'!vP+I!s/'J!s/'K!s/'L!s/'M!s/%S3Xf;!#>_+5fwO1!vm'!#>_~!#>_~!#>_~!#>_~!#>_~!#>_S!#>Q~!#>Q~!#>QJ1!s:~!s:~!s:~!s:v!#>=~!#>=3SQ2!#>=~!#>=~!#>=~!#>=~!#>=T~!#>=$~!#:Y$r!s/'q!s/&31!s8'H!s8'2!s/'3!s/&2y!s8'4!s/'5!s/'6!s/'7!sS'p!s8'8!s/'9!s/':!t:'s!sS'\!sA';!sA't!s/'u!sJ']!sJ'<!s/'=!sA'v!s8'>!s/'?!s/'@!sJ'!u`'2!ur'3A!s/'B!s/'C!s/'D!s/'E!s/'F!s/'G!s/&1w!s8'!vP+I!s/'J!s/'K!s/'L!s/'M!s/%S3Yf<!#>=+6fxO1!vd'!#>=~!#>=~!#>=~!#>=~!#>=~!#>=E!#>/~!#>/~!#>/61!s:~!s:~!s:~!s:v!#=s~!#=s3TQ2!#=s~!#=s~!#=s~!#=s~!#=sSp+01@O1Q30!s0&O4Q1r!s2-q!s2,31!s>-H!s>-2!s2-3!s2,2y!s>-4!s2-5!s2-6!s2-7!sb-p!s>-8!s2-9!s2-:!t^-s!sb-\!sJ-;!sJ-t!s2-u!sV-]!sV-<!s2-=!sJ-v!s>->!s2-?!s2-@!sV-!vV-2!vn-3A!s2-B!s2-C!s2-D!s2-E!s2-F!s2-G!s2,1w!s>-!w^/I!s2-J!s2-K!s2-L!s2-M!s2+S3Zf=!#?J+7fyO1!wf-!#?M~!#?M~!#?M~!#?M~!#?M~!#?M7!#??~!#??~1!s:~!s:~!s:~!s:v!#?'~!#?'3UQ2!#?'~!#?'~!#?'~!#?'~!#?'WA!#?''A!#:3$r!s2-q!s2,!#?'$!s>&H!s>-2!s2-3!s2,!#?'$!s>&4!s2-5!s2-6!s2-7!sb-p!s>-8!s2-9!s2-:!t^-s!sb-\!sJ-;!sJ-t!s2-u!sV-]!sV-<!s2-=!sJ-v!s>->!s2-?!s2-@!sV-!vV-2!vn-!#?'$!s2&B!s2-C!s2-D!s2-E!s2-F!s2-G!s2,!#?'$!s>&!w^/I!s2-J!s2-K!s2-L!s2-M!s2+S3[f>!$FJ+pfzO1!wZ-!#?'~!#?'~!#?'~!#?'~!#?'~!#?'%!#>u~!#>uj1!s:~!s:~!s:~!s:v!#>a~!#>a3VQ2!#>a~!#>a~!#>a~!#>a~!#>aWB!#>a'B!#9i$r!s2-q!s2,!#>a$!s>&H!s>-2!s2-3!s2,!#>a$!s>&4!s2-5!s2-6!s2-7!sb-p!s>-8!s2-9!s2-:!t^-s!sb-\!sJ-;!sJ-t!s2-u!sV-]!sV-<!s2-=!sJ-v!s>->!s2-?!s2-@!sV-!vV-2!vn-!#>a$!s2&B!s2-C!s2-D!s2-E!s2-F!s2-G!s2,!#>a$!s>&!w^/I!s2-J!s2-K!s2-L!s2-M!s2+S3\f?!#Vf+8f{O1!wN-!#>a~!#>a~!#>a~!#>a~!#>aw!#>S~!#>SV1!s:~!s:~!s:~!s:v!#>?~!#>?3!#>6$!#>?~!#>?~!#>?~!#>?~!#>?TC!#>?'C!#9G$r!s2-q!s2,!#>?$!s>&H!s>-2!s2-3!s2,!#>?$!s>&4!s2-5!s2-6!s2-7!sb-p!s>-8!s2-9!s2-:!t^-s!sb-\!sJ-;!sJ-t!s2-u!sV-]!sV-<!s2-=!sJ-v!s>->!s2-?!s2-@!sV-!vV-2!vn-!#>?$!s2&B!s2-C!s2-D!s2-E!s2-F!s2-G!s2,!#>?$!s>&!w^/I!s2-J!s2-K!s2-L!s2-M!s2+S3]f@!#>?+9f|O1!wB-!#>?~!#>?~!#>?~!#>?~!#>?i!#>1~!#>1B1!s:~!s:~!s:~!s:v!#=u~!#=u3XQ2!#=u~!#=u~!#=u~!#=u~!#=uWD!#=u'D!#8}$r!s2-q!s2,!#=u$!s>&H!s>-2!s2-3!s2,!#=u$!s>&4!s2-5!s2-6!s2-7!sb-p!s>-8!s2-9!s2-:!t^-s!sb-\!sJ-;!sJ-t!s2-u!sV-]!sV-<!s2-=!sJ-v!s>->!s2-?!s2-@!sV-!vV-2!vn-!#=u$!s2&B!s2-C!s2-D!s2-E!s2-F!s2-G!s2,!#=u$!s>&!w^/I!s2-J!s2-K!s2-L!s2-M!s2+S3^fA!#=u+:f}O1!w6-!#=u~!#=u~!#=u~!#=u~!#=u[!#=g~!#=g-1!s:~!s:~!s:~!s:v!#=S~!#=S3YQ2!#=S~!#=S~!#=S~!#=S~!#=SWE!#=S'E!#8[$r!s2-q!s2,!#=S$!s>&H!s>-2!s2-3!s2,!#=S$!s>&4!s2-5!s2-6!s2-7!sb-p!s>-8!s2-9!s2-:!t^-s!sb-\!sJ-;!sJ-t!s2-u!sV-]!sV-<!s2-=!sJ-v!s>->!s2-?!s2-@!sV-!vV-2!vn-!#=S$!s2&B!s2-C!s2-D!s2-E!s2-F!s2-G!s2,!#=S$!s>&!w^/I!s2-J!s2-K!s2-L!s2-M!s2+S3_fB!&=7+sf~O1!w&-!#=S~!#=S~!#=S~!#=S~!#=SM!#=Ev1!s:~!s:~!s:~!s:v!#=1~!#=13ZQ2!#=1~!#=1~!#=1~!#=1~!#=1WF!#=1'F!#89$r!s2-q!s2,!#=1$!s>&H!s>-2!s2-3!s2,!#=1$!s>&4!s2-5!s2-6!s2-7!sb-p!s>-8!s2-9!s2-:!t^-s!sb-\!sJ-;!sJ-t!s2-u!sV-]!sV-<!s2-=!sJ-v!s>->!s2-?!s2-@!sV-!vV-2!vn-!#=1$!s2&B!s2-C!s2-D!s2-E!s2-F!s2-G!s2,!#=1$!s>&!w^/I!s2-J!s2-K!s2-L!s2-M!s2+S3`fC!$AQ+!$]G&!vy-!#=4~!#=4~!#=4~!#=4~!#=4?!#<~b1!s:~!s:~!s:~!s:v!#<j~!#<j3[Q2!#<j~!#<j~!#<j~!#<j~!#<jWG!#<j'G!#7r$r!s2-q!s2,!#<j$!s>&H!s>-2!s2-3!s2,!#<j$!s>&4!s2-5!s2-6!s2-7!sb-p!s>-8!s2-9!s2-:!t^-s!sb-\!sJ-;!sJ-t!s2-u!sV-]!sV-<!s2-=!sJ-v!s>->!s2-?!s2-@!sV-!vV-2!vn-!#<j$!s2&B!s2-C!s2-D!s2-E!s2-F!s2-G!s2,!#<j$!s>&!w^/I!s2-J!s2-K!s2-L!s2-M!s2+S3afD!#iJ+!$Zz&!vm-!#<j~!#<j~!#<j~!#<j~!#<j1!#<\E1!#:D~!#:D~!s:~!s:}!#<H~!#<H3\Q2!#<H~!#<H~!#<H~!#<H~!#<HWH!#<H'H!#7P$r!s2-q!s2,!#<H$!s>&H!s>-2!s2-3!s2,!#<H$!s>&4!s2-5!s2-6!s2-7!sb-p!s>-8!s2-9!s2-:!t^-s!sb-\!sJ-;!sJ-t!s2-u!sV-]!sV-<!s2-=!sJ-v!s>->!s2-?!s2-@!sV-!vV-2!vn-!#<H$!s2&B!s2-C!s2-D!s2-E!s2-F!s2-G!s2,!#<H$!s>&!w^/I!s2-J!s2-K!s2-L!s2-M!s2+S3bfE!#h?+!$XU&!va-!#<H~!#<H~!#<H~!#<H~!#<:;!#:J~!#:J~!#:JC!s:~!s:T!#;~~!#;~3]Q2!#;~~!#;~~!#;~~!#;~~!#;~WI!#;~'I!#7-$r!s2-q!s2,!#;~$!s>&H!s>-2!s2-3!s2,!#;~$!s>&4!s2-5!s2-6!s2-7!sb-p!s>-8!s2-9!s2-:!t^-s!sb-\!sJ-;!sJ-t!s2-u!sV-]!sV-<!s2-=!sJ-v!s>->!s2-?!s2-@!sV-!vV-2!vn-!#;~$!s2&B!s2-C!s2-D!s2-E!s2-F!s2-G!s2,!#;~$!s>&!w^/I!s2-J!s2-K!s2-L!s2-M!s2+S3cfF!#;~+!$V0&!vU-!#;~~!#;~~!#;~~!#;~qf0!#6\/!#;p~!#;p~!#;p~!#;ph!#;\~!#;\3^Q2!#;\~!#;\~!#;\~!#;\~!#;\WJ!#;\'J!#6d$r!s2-q!s2,!#;\$!s>&H!s>-2!s2-3!s2,!#;\$!s>&4!s2-5!s2-6!s2-7!sb-p!s>-8!s2-9!s2-:!t^-s!sb-\!sJ-;!sJ-t!s2-u!sV-]!sV-<!s2-=!sJ-v!s>->!s2-?!s2-@!sV-!vV-2!vn-!#;\$!s2&B!s2-C!s2-D!s2-E!s2-F!s2-G!s2,!#;\$!s>&!w^/I!s2-J!s2-K!s2-L!s2-M!s2+S3dfG!#{j+!$Sc&!vI-!#;\~!#;\~!#;\~!#;\c!#;N~!#;N~!#;N~!#;Nc!#;:~!#;:3_Q2!#;:~!#;:~!#;:~!#;:~!#;:WK!#;:'K!#6B$r!s2-q!s2,!#;:$!s>&H!s>-2!s2-3!s2,!#;:$!s>&4!s2-5!s2-6!s2-7!sb-p!s>-8!s2-9!s2-:!t^-s!sb-\!sJ-;!sJ-t!s2-u!sV-]!sV-<!s2-=!sJ-v!s>->!s2-?!s2-@!sV-!vV-2!vn-!#;:$!s2&B!s2-C!s2-D!s2-E!s2-F!s2-G!s2,!#;:$!s>&!w^/I!s2-J!s2-K!s2-L!s2-M!s2+S3efH!#z:+!$Q>&!v=-!#;:~!#;:~!#;:~!#;:U!#;+~!#;+~!#;+~!#;+O!#:p~!#:p3`Q2!#:p~!#:p~!#:p~!#:p~!#:pWL!#:p'L!#5x$r!s2-q!s2,!#:p$!s>&H!s>-2!s2-3!s2,!#:p$!s>&4!s2-5!s2-6!s2-7!sb-p!s>-8!s2-9!s2-:!t^-s!sb-\!sJ-;!sJ-t!s2-u!sV-]!sV-<!s2-=!sJ-v!s>->!s2-?!s2-@!sV-!vV-2!vn-!#:p$!s2&B!s2-C!s2-D!s2-E!s2-F!s2-G!s2,!#:p$!s>&!w^/I!s2-J!s2-K!s2-L!s2-M!s2+S3ffI!#:p+!$Nq&!v1-!#:p~!#:p~!#:p~!#:pG!#:b~!#:b~!#:b~!#:b;!#:N~!#:N3aQ2!#:N~!#:N~!#:N~!#:N~!#:NWM!#:N'M!#5V$r!s2-q!s2,!#:N$!s>&H!s>-2!s2-3!s2,!#:N$!s>&4!s2-5!s2-6!s2-7!sb-p!s>-8!s2-9!s2-:!t^-s!sb-\!sJ-;!sJ-t!s2-u!sV-]!sV-<!s2-=!sJ-v!s>->!s2-?!s2-@!sV-!vV-2!vn-!#:N$!s2&B!s2-C!s2-D!s2-E!s2-F!s2-G!s2,!#:N$!s>&!w^/I!s2-J!s2-K!s2-L!s2-M!s2+S3gfJ!#bT+!$LI&!u}-!#:N~!#:N~!#:N~!#:N9!#:@~!#:@~!#:@~!s:$!#:+~!#:+3bQ2!#:+~!#:+~!#:+~!#:+~!#:+WN!#:+'N!#54$r!s2-q!s2,!#:+$!s>&H!s>-2!s2-3!s2,!#:+$!s>&4!s2-5!s2-6!s2-7!sb-p!s>-8!s2-9!s2-:!t^-s!sb-\!sJ-;!sJ-t!s2-u!sV-]!sV-<!s2-=!sJ-v!s>->!s2-?!s2-@!sV-!vV-2!vn-!#:+$!s2&B!s2-C!s2-D!s2-E!s2-F!s2-G!s2,!#:+$!s>&!w^/I!s2-J!s2-K!s2-L!s2-M!s2+S3hfK!#MT+!$Iy&!uq-!#:+~!#:+~!#:+~!#:+'!#9v~!#9v~!#9vo!#9b~!#9b3cQ2!#9b~!#9b~!#9b~!#9b~!#9bWO!#9b'O!#4j$r!s2-q!s2,!#9b$!s>&H!s>-2!s2-3!s2,!#9b$!s>&4!s2-5!s2-6!s2-7!sb-p!s>-8!s2-9!s2-:!t^-s!sb-\!sJ-;!sJ-t!s2-u!sV-]!sV-<!s2-=!sJ-v!s>->!s2-?!s2-@!sV-!vV-2!vn-!#9b$!s2&B!s2-C!s2-D!s2-E!s2-F!s2-G!s2,!#9b$!s>&!w^/I!s2-J!s2-K!s2-L!s2-M!s2+S3ifL!#9b+!$GQ&!ue-!#9b~!#9b~!#9by!#9T~!#9T~!#9T[!#9@~!#9@3dQ2!#9@~!#9@~!#9@~!#9@~!#9@WP!#9@'P!#4H$r!s2-q!s2,!#9@$!s>&H!s>-2!s2-3!s2,!#9@$!s>&4!s2-5!s2-6!s2-7!sb-p!s>-8!s2-9!s2-:!t^-s!sb-\!sJ-;!sJ-t!s2-u!sV-]!sV-<!s2-=!sJ-v!s>->!s2-?!s2-@!sV-!vV-2!vn-!#9@$!s2&B!s2-C!s2-D!s2-E!s2-F!s2-G!s2,!#9@$!s>&!w^/I!s2-J!s2-K!s2-L!s2-M!s2+S3jfM!#9@+!$E%&!uY-!#9@~!#9@~!#9@k!#92~!#92~!#92G!#8v~!#8v3eQ2!#8v~!#8v~!#8v~!#8v~!#8vWQ!#8v'Q!#3~$r!s2-q!s2,!#8v$!s>&H!s>-2!s2-3!s2,!#8v$!s>&4!s2-5!s2-6!s2-7!sb-p!s>-8!s2-9!s2-:!t^-s!sb-\!sJ-;!sJ-t!s2-u!sV-]!sV-<!s2-=!sJ-v!s>->!s2-?!s2-@!sV-!vV-2!vn-!#8v$!s2&B!s2-C!s2-D!s2-E!s2-F!s2-G!s2,!#8v$!s>&!w^/I!s2-J!s2-K!s2-L!s2-M!s2+S3kfN!#pz+!$BY&!uM-!#8v~!#8v~!#8v]!#8h~!#8h~!#8h3!#8T~!#8T3fQ2!#8T~!#8T~!#8T~!#8T~!#8TWR!#8T'R!#3\$r!s2-q!s2,!#8T$!s>&H!s>-2!s2-3!s2,!#8T$!s>&4!s2-5!s2-6!s2-7!sb-p!s>-8!s2-9!s2-:!t^-s!sb-\!sJ-;!sJ-t!s2-u!sV-]!sV-<!s2-=!sJ-v!s>->!s2-?!s2-@!sV-!vV-2!vn-!#8T$!s2&B!s2-C!s2-D!s2-E!s2-F!s2-G!s2,!#8T$!s>&!w^/I!s2-J!s2-K!s2-L!s2-M!s2+S3lfO!#8T+!$@1&!uA-!#8T~!#8T~!#8TO!#8F~!#8F{!#82~!#823gQ2!#82~!#82~!#82~!#82~!#82WS!#82'S!#3:$r!s2-q!s2,!#82$!s>&H!s>-2!s2-3!s2,!#82$!s>&4!s2-5!s2-6!s2-7!sb-p!s>-8!s2-9!s2-:!t^-s!sb-\!sJ-;!sJ-t!s2-u!sV-]!sV-<!s2-=!sJ-v!s>->!s2-?!s2-@!sV-!vV-2!vn-!#82$!s2&B!s2-C!s2-D!s2-E!s2-F!s2-G!s2,!#82$!s>&!w^/I!s2-J!s2-K!s2-L!s2-M!s2+S3mfP!#[X+!$=a&!u5-!#82~!#82~!#82A!#7|~!#7|g!#7h~!#7h3hQ2!#7h~!#7h~!#7h~!#7h~!#7hWT!#7h'T!~p%r!s2-q!s2,!#7h$!s>&H!s>-2!s2-3!s2,!#7h$!s>&4!s2-5!s2-6!s2-7!sb-p!s>-8!s2-9!s2-:!t^-s!sb-\!sJ-;!sJ-t!s2-u!sV-]!sV-<!s2-=!sJ-v!s>->!s2-?!s2-@!sV-!vV-2!vn-!#5Y$!s2&B!s2-C!s2-D!s2-E!s2-F!s2-G!s2,!#7h$!s>&!w^/I!s2-J!s2-K!s2-L!s2-M!s2+S3nfQ!#7h+!$;9&!u%-!#7h~!#7h~!#7h3!#7Z~!#7ZS!#7F~!#7F3iQ2!#7F~!#7F~!#7F~!#7F~!#7FWU!#7F'U!~N%r!s2-q!s2,!#7F$!s>&H!s>-2!s2-3!s2,!#7F$!s>&4!s2-5!s2-6!s2-7!sb-p!s>-8!s2-9!s2-:!t^-s!sb-\!sJ-;!sJ-t!s2-u!sV-]!sV-<!s2-=!sJ-v!s>->!s2-?!s2-@!sV-!vV-2!vn-!#7F$!s2&B!s2-C!s2-D!s2-E!s2-F!s2-G!s2,!#7F$!s>&!w^/I!s2-J!s2-K!s2-L!s2-M!s2+S3ofR!#7F+!$8i&!tu-!#7F~!#7F~!#78~!#78B!#6|~!#6|3j!~{$!#6|~!#6|~!#6|~!#6|~!#6|TV!#6|'V!~+%r!s2-q!s2,!#6|$!s>&H!s>-2!s2-3!s2,!#6|$!s>&4!s2-5!s2-6!s2-7!sb-p!s>-8!s2-9!s2-:!t^-s!sb-\!sJ-;!sJ-t!s2-u!sV-]!sV-<!s2-=!sJ-v!s>->!s2-?!s2-@!sV-!vV-2!vn-!#6|$!s2&B!s2-C!s2-D!s2-E!s2-F!s2-G!s2,!#6|$!s>&!w^/I!s2-J!s2-K!s2-L!s2-M!s2+S3pfS!#6|+!$6A&!ti-!#6|~!#6|s!#6n~!#6n'!#6Z~!#6Z3k!~Y$!#6Z~!#6Z~!#6Z~!#6Z~!#6ZTW!#6Z'W!}b%r!s2-q!s2,!#6Z$!s>&H!s>-2!s2-3!s2,!#6Z$!s>&4!s2-5!s2-6!s2-7!sb-p!s>-8!s2-9!s2-:!t^-s!sb-\!sJ-;!sJ-t!s2-u!sV-]!sV-<!s2-=!sJ-v!s>->!s2-?!s2-@!sV-!vV-2!vn-!#6Z$!s2&B!s2-C!s2-D!s2-E!s2-F!s2-G!s2,!#6Z$!s>&!w^/I!s2-J!s2-K!s2-L!s2-M!s2+S3q!1]7$!#6Z$!$3q&!t]-!#6Z~!#6Ze!#6Ls!#68~!#683l!~7$!#68~!#68~!#68~!#68~!#68TX!#68'X!}@%r!s2-q!s2,!#68$!s>&H!s>-2!s2-3!s2,!#68$!s>&4!s2-5!s2-6!s2-7!sb-p!s>-8!s2-9!s2-:!t^-s!sb-\!sJ-;!sJ-t!s2-u!sV-]!sV-<!s2-=!sJ-v!s>->!s2-?!s2-@!sV-!vV-2!vn-!#68$!s2&B!s2-C!s2-D!s2-E!s2-F!s2-G!s2,!#68$!s>&!w^/I!s2-J!s2-K!s2-L!s2-M!s2+S3rfU!#68+!$1I&!tQ-!#68~!#68W!#6&_!#5n~!#5n3m!}m$!#5n~!#5n~!#5n~!#5n~!#5nTY!#5n'Y!|v%r!s2-q!s2,!#5n$!s>&H!s>-2!s2-3!s2,!#5n$!s>&4!s2-5!s2-6!s2-7!sb-p!s>-8!s2-9!s2-:!t^-s!sb-\!sJ-;!sJ-t!s2-u!sV-]!sV-<!s2-=!sJ-v!s>->!s2-?!s2-@!sV-!vV-2!vn-!#5n$!s2&B!s2-C!s2-D!s2-E!s2-F!s2-G!s2,!#5n$!s>&!w^/I!s2-J!s2-K!s2-L!s2-M!s2+S3s!1sN$!#5n$!$-y&!tE-!#5n~!#5nI!#5`K!#5L~!#5L3n!}K$!#5L~!#5L~!#5L~!#5L~!#5LTZ!#5L'Z!|T%r!s2-q!s2,!#5L$!s>&H!s>-2!s2-3!s2,!#5L$!s>&4!s2-5!s2-6!s2-7!sb-p!s>-8!s2-9!s2-:!t^-s!sb-\!sJ-;!sJ-t!s2-u!sV-]!sV-<!s2-=!sJ-v!s>->!s2-?!s2-@!sV-!vV-2!vn-!#5L$!s2&B!s2-C!s2-D!s2-E!s2-F!s2-G!s2,!#5L$!s>&!w^/I!s2-J!s2-K!s2-L!s2-M!s2+S3tfW!#5L'!$+Q'!t9-!#5L&2Q!#5L/2Q!#5L32Q!#5L3!s9+S!s95R!s95!~`%Q!#5>9!#5&~!#5&3o!}%$!#5&~!#5&~!#5&~!#5&~!#5&T[!#5&'[!|2%r!s2-q!s2,!#5&$!s>&H!s>-2!s2-3!s2,!#5&$!s>&4!s2-5!s2-6!s2-7!sb-p!s>-8!s2-9!s2-:!t^-s!sb-\!sJ-;!sJ-t!s2-u!sV-]!sV-<!s2-=!sJ-v!s>->!s2-?!s2-@!sV-!vV-2!vn-!#5&$!s2&B!s2-C!s2-D!s2-E!s2-F!s2-G!s2,!#3o$!s>&!w^/I!s2-J!s2-K!s2-L!s2-M!s2+fX!#5#$2Q!$%~+!t&-!#CM'!}]'!#CR-!s:%!#CW4!s>&!#C\3!s>0S!s>:R!s>5!#577!#4{{p!|z$!#4{~!#4{~!#4{~!#4{~!#4{T\!#4{'\!|'%r!s2-q!s2,!#4{$!s>&H!s>-2!s2-3!s2,!#4{$!s>&4!s2-5!s2-6!s2-7!sb-p!s>-8!s2-9!s2-:!t^-s!sb-\!sJ-;!sJ-t!s2-u!sV-]!sV-<!s2-=!sJ-v!s>->!s2-?!s2-@!sV-!vV-2!vn-!#4{$!s2&B!s2-C!s2-D!s2-E!s2-F!s2-G!s2,!#4{$!s>&!w^/I!s2-J!s2-K!s2-L!s2-M!s2+fY!#B|%!}>&!$#v'!s{-!#5$~!#5$3!#4hs!#4T'q!|S$!#4T~!#4T~!#4T~!#4T~!#4TT]!#4T']!{\%r!s2-q!s2,!#4T$!s>&H!s>-2!s2-3!s2,!#4T$!s>&4!s2-5!s2-6!s2-7!sb-p!s>-8!s2-9!s2-:!t^-s!sb-\!sJ-;!sJ-t!s2-u!sV-]!sV-<!s2-=!sJ-v!s>->!s2-?!s2-@!sV-!vV-2!vn-!#4T$!s2&B!s2-C!s2-D!s2-E!s2-F!s2-G!s2,!#4T$!s>&!w^/I!s2-J!s2-K!s2-L!s2-M!s2+fZ!#4T1!#}d&!so-!#4Tw!#4<_!#4$'r!|#$!#4$~!#4$~!#4$~!#4$~!#4$T^!#4$'^!{0%r!s2-q!s2,!#4$$!s>&H!s>-2!s2-3!s2,!#4$$!s>&4!s2-5!s2-6!s2-7!sb-p!s>-8!s2-9!s2-:!t^-s!sb-\!sJ-;!sJ-t!s2-u!sV-]!sV-<!s2-=!sJ-v!s>->!s2-?!s2-@!sV-!vV-2!vn-!#4$$!s2&B!s2-C!s2-D!s2-E!s2-F!s2-G!s2,!#4$$!s>&!w^/I!s2-J!s2-K!s2-L!s2-M!s2+f[!#4$1!$%-+!sc+!#4$_!#3hK!#3T's!{S$!#3T~!#3T~!#3T~!#3T~!#3TT_!#3T'_!z\%r!s2-q!s2,!#3T$!s>&H!s>-2!s2-3!s2,!#3T$!s>&4!s2-5!s2-6!s2-7!sb-p!s>-8!s2-9!s2-:!t^-s!sb-\!sJ-;!sJ-t!s2-u!sV-]!sV-<!s2-=!sJ-v!s>->!s2-?!s2-@!sV-!vV-2!vn-!#3T$!s2&B!s2-C!s2-D!s2-E!s2-F!s2-G!s2,!#3T$!s>&!w^/I!s2-J!s2-K!s2-L!s2-M!s2+f\!#3T1!#xz&!sW-!#j/'W!#j/0Wf0!#327!~v+t!zu$!~v~!~v~!~v~!~v~!~vY`!~v+`!y~%r!s2-q!s2,!~v%!s>&H!s>-2!s2-3!s2,!~v%!s>&4!s2-5!s2-6!s2-7!sb-p!s>-8!s2-9!s2-:!t^-s!sb-\!sJ-;!sJ-t!s2-u!sV-]!sV-<!s2-=!sJ-v!s>->!s2-?!s2-@!sV-!vV-2!vn-!~v%!s2&B!s2-C!s2-D!s2-E!s2-F!s2-G!s2,!~v%!s>&!w^/I!s2-J!s2-K!s2-L!s2-M!s2+f]!#gy%W!#v;+!sF-3!sB0[!sB+a!sB'!#3V0\!s0+b!sG4!#Sh+!s0$c!sG4!#AU&!s0&d!sG4!#5T&!s0&e!tn+Q!v+,!s0&f!sc+!#xJ&a!#xJ'g!sB-!v|%bO!$/4&h!sB/F!tv&!s0&i!sB/E!tq&!s0&j!sB/D!tl&!s0&k!sB/C!tl&!s0&l!sB/B!tl&!s0&m!sB/A!tl&!s0&n!sB-!z4%iO!%I:&o!sB/q!tl&!s0%20!sz/@!tl&!s0%21!sB/?!tl&!s0%22!sB/>!tl&!s0%23!t>/v!tl&!s0%24!s^/=!tl&!s0%25!sB/<!tl&!s0&6!sz/]!tl&!s0&7!sB-!~<$22O!'Gd%28!sB/t!tl&!s0&9!t>/;!tl&!s0&:!t>/\!tl&!s0&;!sz/s!tl&!s0&<!sz/:!tl&!s0&=!sB/9!tl&!s0&>!sB/8!tl&!s0&?!tZ/p!tl&!s0&@!s^/7!tl&!s0&A!sB/6!tl&!s0&B!sB/5!tl&!s0&C!sB/4!tl&!s0&D!tZ/y!tl&!s0&E!s^/3!tl&!s0&F!sB/2!tl&!s0&G!vn/H!tl&!s0&H!s^/1!tl&!s0&I!s^/q!tl&!s0&J!sB/r!tl&!s0&K!sz/0!tl&!s0&L!s^/K!tl&!s0&MO1O3f5!3U-$!s+~!s+~!s+uf0O1i2:1HpB212:f0O1!s0~!s0~!s0~!s0~!s0k!}5+!1mX$!1nJ$3g02Z<S3uQ!1V}$Q1IO2g02ZYS3vg02[9S3wQ3v!3YQ$GQ3vQ!sR%!2Li%2f0O3Q3v!sB0q!sB1p-0f1!tL%f_!2K3+TQ1I!/z[&2S3x!2CV&6Q17O1Q!3_I%g02[SS3y!sc$!2C}'TQ1If_O2Q1Tf_Q1^!2>H$S3zO2n010!s#$20!2Ia&!un'yO!2LZ8!s>$!2LZ7!s@$M!s@<!2LZ4!s=$!2LZ/S3{i2;2GZpB112;i2<2G0!s2$<!v4%!vU+!2NI%2S3|g02\5S3}!#4W&f^!u/&!#IP$=!s^+f1!w`$!sP-2f!2LV'S3~!s;&1f0O3S40!s^,2f1!s^&S4!3d7%Q4!wl'3f2!sj'g02\U!t4%f1n20!v|'1!v}$000i2=1mpB012=i2>1n!s1$>!tx&3~!u`$=!s+$>f0!z5&Q1If!2Hg+!s:+!uW'g02]5S42g02]US43g02^AS44g02^mS45!sI%_VS46!s1%`?S47Q4!s1$^S48!3FO%49Q!sS'a=S4:!s1&f!s-%bG!3F}$2S4;Q!sp$Q47Q!sc$2S4<O3!s;'8O2S4=O3!|;$beS4>O2Q42Q43Q44!t0%Q!t'$Q4;Q49O3!s:'<Q!s]%Q4>!|c$cQQ43O1!sp&d1S4?!s7$g02dQ!tc%do!x2$O2f1g02eM!{j$O4g02ek!{v'fIS4@g02fmS4A!s;'gXS4Bg02h7S4CQ4Cg02hWS4Dg02i7S4EQ!sQ&Q4BQ!sG$Q!sB%[S4F!tI%jFS4!wV%2!v7+Hg02jiS4IQ!sA&3O2S4J!t_$kPS4KO7Q1:Q4CO1Q4@!t27Q!tI9Q!tD$Q4HQ4Ig02l0!t+$IO2S4LO4Q!t#1!sh@JQ4IQ!s[+O8O8g02lS!sY,D!wB$m5f0f2Q3w!{f$}!#4|&g02mgf0f2!{s&dg02nS!t[%f1O3O4i2?4__ffpB212?i2@8__varmap!s8$@i2A5__wit!s5$Ai2B4__x1!{m$Bi2C4__x!2L4$C!{{&!}=%17f!3,o$S4MQ4M!||%!s++12B!s+$C!|B%u!#7X${O1f7f1O4i2D7__arith!tE$D!|Y,z!|Y&g02o2S4N!s@,{!#5U9{!#5U%S4O!#5>4{!#5X%S4P!sC:NO3S4Q!#5^1{!#5^%S4R!#5a&f!2P3$Z!sK0g02oMS4SO3Q2ZQ4O!s+$P!s+$QQ4R!#6A%4T!2[9'!-xz$Q1[!2Zk-4T!tK-H!sG%IO3O1!sI-OQ16Q4?!y'$p-0g030iS4U!tx%!2w1'32@S4Vf}O1!2\g$!s2%g033\S4Wg034:S4X!t0%VQ1\!s%O!3Sr+!s$:S4Y!ug%!uA&4V!uA+i2E1xi2F1ln10112E00021012F0!2T0,4Pg035US4Zg0370S4[!uU$!sn%!2SJ&!vx$Zg038FS4\!sG6!tR'!xZ1|O!#;k:|O!#;k:|O!#;k7|O!#;k0fx!y,0}O1Q!y$'!s;0!zc%]!s>5!z^$^!s>5!zY$_!s;2!zT$`!#=5&!ym,~!ym4!sv/~!tN+a!s>5!tN$b!s>5!tN$c!s;2O!2\Z&!zr/p!+Z}%!zu4a!zu1Q4U!sl%!2{L&4Vp!,v+%!zn&!s5&Q4WQ4X!s}'!yo4!t>/!yh@bQ4ZQ4[!tC$!s]+!ya,c!sE$\!sE9!y_,!v8-!tH+!vk$d!sA8!vn$e!sA8!vq$f!s>5!vt<A!vt7d!vt4!so+!vw1B!vw1B!vw/A!vw;A!vwGe!vw%!wh+!x6,!vz'f!vz%!sH<!}\6!tL+!}_7!sC+M!sC?!}e4!s@+!}h/0!wc3B!xA+g!sA8!xA$h!sA8!xA$i!s>5!}_$j!xD9C!xD6!sg/C!t]&!xV8C!xV5E!xV1E!xV/D!xV;D!xVF!tc4MO3!xh,C!xF+D!xh-!sZ4N!sZ&\!sZ<!tj$4N!w~3!3s4&S4kO1S4l!xc6!3s=&S4mO1S4n!sI;!wl$oO1S4p!sF8!wt$qO1S4rO2S4sO2Q4kf2g039_S4t!sW0E!te+u!y$3E!t]+v!sA8!tU$w!s>5!tM$xO2S4yO2S4zf0O3f9O2i2G1EpB012GQ4leQ4NQ4nQ4sQ4m!tk$:9S4{Q4uQ4zQ4tQ4vQ4yf0O3!sd%!s_'n!s_%pQ4rQ4of2Q!sZ,{!sZ%!sc$wQ4x!sc%!se1peQ4q!s\9{!s\=reO4O4O4i2H3_H0!s=$Hi2I2HR!s2$I!#NU$n2011!#NS&!s/&!sF$:i2J2_H!s2$J!sR=O4i2K1GpB212K!s+$<!#V/$!s_$;!s+$<Q!#PG%|g03:S!#Tp1q!|K%!#Tm6Q!#Th$^!#Th0^O2Q1Tf^!#Th'!se%3xQ3zQ3{f0!t&,t!t&Db!t&1b!t&%b!t&+!sc@c!sc1c!sc%c!sc&!}w-H!#>{$!#Ge+4!3KU&JQ4^!s1,_O1!s-$`!#6%&!3P_'!tN8e!tN1f!tN%f!tN&g03;3!s`4!s6+6!2q8$f0g03;OS4|g03;!#DO%7!#4<$!x|,9g03<H!tE&gO2f1O6Q!sY$<d!u^/p!#6}&!ua-g!uV,h!s1,i!ua&j!ua/O2!yS-!z:%;!z:+0!zf9!z`2!sL9!zG&n0112601020101f0f<!t@&!zs%6i2L2E!{3%L!s~%i2M2EQ!s2$M!t2'1!|@9Ji2N2D!|l%N!t^=i2O3_H4!sM$O!uY2!}A<P3_H3!s3$P!sSEQ3_H!~f%Q!sSER3_H!#P~$R!sSC!s+$H!sLHJ!sLBHi2S2LG!s2$S!xPh:i2T2AT!s2$!s+%1!sX21!$9V$E!s~12!sLH3!sLC!tlEU2D!y^%U!ufH0!sL7!t@%i2V2HD!sL$V!t+'W3gz!46k$Wi2X2d!31@$X!s+$5i2Y2pv!s2$Yi2Z1!{B%Z!s+$=o").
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

  Lemma allocinj_cells_frame_out : forall (m m' : mem) W (d : dstate bptr DslZlib.zt DslZlib.zobj),
    allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d -> munch W m m' -> wmono psegs m m' -> wout W ->
    allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d.
  Proof.
    ltac2:(KReplay.run1z (kr_t_ZcC2LoopU ()) [] "#&JYp%1p%2p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1g002;Q10Q11Q!sG%9O1S1:O1pB1!t7$;Q1;g02d1S1<g03=CO1g03>Eg03?QS1=g03@ZS1>g03A[S1?O3g03B^S1@Q1>Q1?g03CoS1Ag03E7S1Bg03FDS1Cf3f0O7g00=hS1Dg03GOS1EQ1Af4Q1Bg02]5S1Fg03HUS1Gg03IZg03J_S1HQ19g00Y1S1IQ!uX$2O1g02cQS1JQ1GO1O3S1KO4Q1DQ!sy&g00YkS1LQ1BQ1IQ!v/%MO2S1NQ1FQ!t/$KES1OQ1HQ18g03LJS1PQ1=!u<%f1O4O2O1!sS%Q!sN-MWS1Q!sN6!tX'O3!tW0Q!tR,6O1S1RO2S1S!tR+NdS1T!t&+OiS1Ug03Q1S1Vg03R>S1Wg03SPS1X!tB11O2!tF24g00=NS1YQ1<Q1:O1S1ZQ1ZQ1Dg00IFS1[g03TYS1\g03U8S1]Q1:f0O2S1^g03UXS1_g02`?S1`Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%Xg02`^O1!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$>S1aQ1]Q1VQ1WQ!%a3-2O4O1S1bO2O2O3!%bE%5Q1C!%b2'UoS1cQ1ag03W4S1dQ1:g03WQS1eg004IS1fQ1:Q1HQ!%f{$gQ1bO4f0O3O2!%b--O2i204restpB0120!t@$2g03WmS1hf3f5f4O3g03Y1S1iQ1Af6f5!s7$Z5S1jf5O1Q!%g<&Q1AQ1BQ1Cf7f5O7!%h;$!s+/f0!uA&6!sN$!%fL/7Q!%f4&!%e_'Q!%f&-4!%f&7Q!%e}-4!%e}@7Q!%ej&Q!%ee&Q1U!wD64!%eQ8Q1YQ!%eD&Q1[Q1\Q1^Q1_Q!x4;5!x4%k!x408!x4+Q!x/$Q!x&$Q1eQ!wx&gQ1k!wp9!wh/!uM,8!vWB5!vWE5!vWA8!vW=k!vEf6!vE%l!vE09!vEFl!vECQ1hf7f9f8O3Q!z{%:f9O3Q1jf9!zv8;f9!zv@:!w2B7!w2E7!w2A;!zcK8!zcj9!wD%m!wD0<!wDFm!wDED!su,!uK;m!u9f:!u9%n!u90=!u9Fn!u9AQ1hf;f=f<!yU+>f=!yU%=!yU8?f=!yU@>!xKK;!xKj=!v8%o!v80@!v8Fo!v8C!tWR>!tW%p!tW0A!tWFp!tW?Q1hf?fAf@!wg+BfA!wg%A!wg8CfA!wg;!uAL@!uA%q!uA0C!uAFq!uA9!tF-]Q1:f1O2!tM?A!tM%r!tM0D!tMFrO4f1!tM3Q1hfCfEfD!v`+FfE!v`%E!v`8GfE!v`;!u:-3!u:AC!{E+!u7'G!u7F!sj1D!sj$4f4!uI7FfHfG!uI+IfH!uI%HO1g02o2S1s!tF&JQ1IQ!&&F3!&&R1ZeS1tQ1t!s7$t!s%'4!#CH$u!#CiBv!#@w1JQ1LQ1vQ!&$8$w!#9E>H!#9EDH!#9E4S1xO4S1y!tA6RO2S1z!#41GH!y~%{!#442S1|O4S1}!~aTI!sw%~!xf0K!wFD!w8-2Q!w4D20!y\C~!#3W>S21O2S22O2S23O2g03[CS24fKfJfI!v`$KfDf2f1f0Q1Jg02]US25O1Q1<Q25!yt$eMS26Q1f!s3%kS27!s3'i7S28g02fmS29!s;'gXS2:g02h7S2;Q2;g02hWS2<g02i[S2=Q1fg02l0S2>!u;$!vLD7!v-1?!s3/@O2S2Ag03\hS2BQ!sy&vO2S2CO4g02kPS2DO7g02lSQ!ts&Q2<O2S2Eg02m5f0f2g02[9g02ZYS2Fg02\5S2GO2Q1[Q!s6$mgf0f2O2Q2GO3dg02nS!u<$0K;f!w4$S2Hi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3g00YOS2IQ2@!t~$f0i247__arith!sI$4Q1JQ!wQ/Q!wL&Q!wG&Q28!uH,:Q!w3$Q2<Q!w%&3]OS2JQ1fQ2CQ!w2,!&3O$3Q!vL,!wGD!s%5!z|%3O1!s$GS2KO2S2LO4Q2DO7Q2EQ2H!vE%!v9%!v0%Q2I!~3'!tu'Q2KO2f0!v,&!sF'g03^2S2Mg03^RS2NQ1K!t7$!sU%eO;Q1sQ1yQ23Q!{O,wQ1xf@!{O+!vw]Q2A!vZ$!vx2MO2O3S2O!u[F2@Q1w!uN-!t\a!tV%O!x;-5O1S2PO2S2Q!xV&!wAKwQ2P!w<:wQ2MQ2NQ1x!w26}Q22!w2-zQ1|f<!w2}R!w2%R!w2Jz!w2rRQ!vwTz!vw=z!vw'|!vw1g03_[Q1ZQ21f8!w+$!#?t,8!#?t2{!#9z/JQ!#9+D{O4f8!#9+0S2SO4f4!x8,20Q2Sf3!x8n!x/$20O2S2T!x,I20!x,rT!|9,2?O1S2U!#5f'!x=J20Q2U!x=920!x=&2S!x=1O4!s$'!#EY5JfHO7ei252WOpB0125i262WM!s2$6i272MU!s2$7i282A4!s2$8i292LR!s2$9f1f0O2n21110!s#$12!s/&i2:1H!sK$:!#>P$!sQ%i2;1xn20!sV-12;000!sQ%i2<2A3!s2$<!t&'0!t&4!sR'=2A!#?U$=!tV=!sR'>2A1!s2$>!s~E?1d!s1$?i2@1W!s1$@i2A2m'!s2$Ai2B1m!s1$Bo").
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
    /\ RHEAP st LBx m /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d /\ rw_cells psegs m RERRNO [C4 errv] /\ rauxv_ok m ab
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
    ltac2:(KReplay.run1z (kr_t_ZcC2LoopU ()) [] "#&;Op%1p%2p%3p%4p'2g03`5g03aHf0O1g00=hS10g00YOS11g00K;S12g03b\S13f1O1O2Q10Q11Q!s=$d2S14!s=5eJS15!s=+g00IFS16g004IS17g00YkS18Q18Q!s{%Q!sk,!s]&g03OiS19Q17p,3inbO2S1:O3!t4/fcS1;!tK5h<S1<!s=-6Q17Q!t<&9Q17g03iPS1=!sI'!si+!s[&p,2dl!t8$g01APS1>!sj'!sP$Q12O3!s8'<!s8+!t;&!sR+4!sR45!sR-g03j`S1?!s?$7!u4+f0O2S1@g00X5S1Af!wP$1S1Bg0011S1CQ!s%7g001VS1DO1O1S1EO1S1FO1S1GO1!s$+2O2i201bpB0120S1HQ!uw&3O2!s$1!vR13f2O1g03kAS1If2!vG%!wN'6!vl%lPS1J!sN&m_S1K!v`$!w3%Q1=!s\%O2!s[1n<S1Lf2!vB+!s@,oKS1M!s@740ZS1N!t7%41iS1O!x~-Q!tm,!s5%J!tF+!s$+f!sR+3f3!yM0Q14f4!s825!s8-!yZ/3f4!zp%!sE&!sN+!z]/Q1;!sw4<!sw:!vF'!sD&!s_+!sV&!zN,!yu-!sK$!zI24!zI<!sR35!sR0!zD%H!tQ'!y$9!vD'5!vD45!vD:5!vD%!sE&!sN+!vD3!sw3<!sw:!vD'!sD&!s_+!sV&!vD:5!vD45!vD<!sR35!sR0!vD-5!vD5!t}13f6O1Q1If6!uj1!sG%J!sD%!|53!sR$!|50Q1L!sQ%!s;1M!s;7N!s;%!{y3!tO&!s5%J!t2+!s$+!{y,4f7!xI48!xI:8!xI%!sE&!sN+!xI38!xI48!xI@!sD&!s_+!sV&!xI:8!xI48!xI<!sR35!sR0!xI-8!xI:!v0'9!v0:9!v0%!sE&!sN+!v039!v049!v0@!sD&!s_+!sV&!v0:9!v049!v0<!sR35!sR0!v0-9!v03!t{13f:!{Q%:!uh1!sG%J!sD%!{Q3!sR$!{Q4:!{Q7!s;6N!s;%!{Q3!tO&!s5%J!t2+!{Q65f;!x5:<!x5%<!x5'<!x59<!x54<!x5@!sD&!s_+!sV&!x5:<!x54<!x5<!sR35!sR0!x5-<!x5A!ut$=!ut%=!ut'=!ut9=!ut4=!ut@!sD&!s_+!sV&!ut:=!ut4=!ut<!sR35!sR0!ut-=!ut1!ty13f>!{%%>O!{%8>!{%7!sR$!{%4>!{%7!s;6N!s;%!{%3!tO&!s5%J!t2+!{%0!wy1?!wy%?!wy'?!wy9@!wy4@!wy@!sD&!s_+!sV&!wy:@!wy4@!wy<!sR35!sR0!wy-@!wy6!uE'A!uE4A!uE@!sD&!s_+!sV&!uE:A!uE4A!uE<!sR35!sR0!uE-A!uE/!z>3B!z>%B!z>9B!z>7B!z>8B!z>7!s;6N!s;%!z>3B!z>1BO!#6A;;fC!wJ4D!wJ@!sD&;!s/'!sV&!wJ:D!wJ4D!wJ<!sR35!sR0!wJ-D!wJ4!u1'E!u1@!sD&;!s/'!sV&!u1:E!u14E!u1<!sR35!sR0!u1-E!u1,!yS3F!yS%F!yS9F!yS7F!yS8F!yS7!s;6N!s;%!yS3F!yS1F!yS=<fG!w6@H!w6'!s/&<!s/%!w6:H!w64H!w6<!sR35!sR0!w6-H!w6;!tu-I!tu'!s/&<!s/%!tu:I!tu4I!tu<!sR35!sR0!tu-I!tu'!y'3J!y'%J!y'9J!y'7J!y'8J!y'7!s;6N!s;%!y'3J!y'1JO!#:pA!t['K!vz'!s/&<!s/%!vz:L!vz4L!vz<!sR35!sR0!vz-L!vz0!t<-M!t<4M!t<<!sR35!sR0!t<-M!t<%!x63N!x6%N!x69N!x67N!x68N!x67!s;6N!s;%!x63N!x61N!x67!vA-O!vA4O!vA<P!vA4P!vA9P!vA-!sf-Q!sf4Q!sf9QO1!ua0!w#$R!w#%R!w#9R!w#7R!w#8R!w#7!s;6N!s;%!w#3R!w#1R!w#@4fS!uk4S!uk9TO1O3g043=g03U8S1P!u<&UO1O2S1!vJ$1!#dh$^2S1RQ1QO1O2g043bS1SQ1BQ1CQ!#b<&TQ1Bg00ZeS1UQ!s%,!sG'!s$'S1VO2S1WQ1A!uG$TO2S1X!uU'VO2!s?%g00ZHS1YQ1T!s<$S1ZO2pB1000S1[!s/'\!s^'!sl$]g03;lS1^g044JS1_!sc%f1O3pB0000i212HapB0121S1`Q1]Q1^!si'!t-+pB1!sF$ag044np,2SP!ua$GO1S1bO2S1c!sZ%!sA$!wa,b!s1'g00XQ!s^&!sV$dO2S1e!t++!u1$fQ1S!tn$BQ!vN0!vl&gO1S1hO1S1iO1S1jO2S1kQ!vG,j!vG'Q!vB&!sH$l!vB,m!s/'n!u]'!v,%j!v,,!v#'o!v#1l!v#3pg045_!uG/qg00KYS1r!y{'b!yw$S1sO1!s9%!sT&8g046@Q1bg046]!si/tO2Q1dO2O3!tw'ug047:!sJ/v!uY'!s4$w!{|$e!s:$d!s:$!ud,xg047a!sb/y!sN$!tf$!~v%!s4%d!wk&d!s?$!sg,zg048H!sg/{Q1s!uU't!uU$!sR'|g048n!sR/}!sR-d!y,%!sT+~!se$7!tA$7p,4H_DL!~>+!#:T$2S20Q1A!#3S%!s6$1O2S2!u/$20Q2!}?&Q1RQ!}\+d!~f$1!~^$!sJ$f:g02[9S23g049TS24g04::S25!vb'O2Q1weO1S26!tP+f5O2S27Q1Af5!sK&S28f>Q23Q24Q!sc&T!sc%XeS29O1S2:Q1mfBQ!s3%;Q1[Q17g02cQS2<g02]US2=O1g02d1S2>Q!s3'oS2?Q17f!uT$@g02ekS2AQ17!sE$fIS2Bg02fmS2C!s;'gXS2Dg02h7S2EQ2Eg02hWS2Fg02i7S2GQ!sQ&Q2DQ!sG$Q!sB%[S2H!tc%l0S2I!vS$!uR$Jg03\hS2Kg02jFS2L!sA$DO2S2MO4g02kPS2NO7S2Og00;TS2PQ2EO1Q2OO8g02lS!tA,FO2S2Qg02m5f0f2Q23g02ZYS2Rg02\5S2SO2Q16Q!s6$mgf0f2O2Q2SO3dg02nS!td%f1O3O4S2Ti224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!}~$5!sr$@!xC&1!}z05f0!yQ0k!yQ%fEO2i267__arith!s{$6i277__sat52!s7$7i28!s7%49!s7$8i292H0!s2$9i2:2H5!tO$:i2;2H4!s2$;f1f0O2n20010!s#$12!s/&i2<1a!sc$<i2=1r!s1$=i2>1q!s1$>i2?2H3!s2$?i2@2H!tV%@i2A2H1!s2$A!tK'B1H!s1$Bi2C!ts&8!s7$C!ty'D!uC&!t~%Di2E!s7&!sp%E!uZ'F4cst!t[%F!|{'9!#;V-O2S2UeQ2Ug02Z<S2VQ14fV!#<H$2Q2R!|>$Rf0O2S2W!xb%Q!sK%W!sK&f0O3Q2R!sB0Y!sB/!#>H'2R!|3$!s-%g04:[S2Xg04;8S2YQ15fZO1O2Q!s2+n!w+'20000Q14!s;5S2ZQ1KQ1:Q13!se%S2[!#>c'!t?'1K!sx&Q2ZO2!t+:2O3O2i2G2EI!yt$Gf1!uJ0X!uJ&S2\!{Q$!vd$!#zh$!sL&!y4%S2]!sF&6Q17f!{m$S2^!#66%2_!s>&1f0O3S2`!sd,!{E$S2a!sd$S2b!sX%Q2b!sX&3f2O3S2c!s>%g02\U!t@%f1!zP0!s-%0i2H1m!zu$Hi2I1n!s1$IS2d!u/&2_!u]$H!s+$IS2ef!w%'!}r&S2f!#8K&!s='O3S2gQ2X!wj&[!wv%RQ!y1,!sA'\!#7i$!y10!sB'^!sB+!y15!sG$_!xU5h!xU,_!zv$!#D7'K!sX&Q2hO2!x5+J2LT!uP$J!x5,!tN']!y>%i!x59X!vs%!sC&Af!#3|,S2jQ1A!sF&!sU+!sG$!w{&k!w{'kQ1A!wx$!sa&g04<K!wu?!wp%!wk'l!wk'j!wk1mf0!vB,f1!tp$!s7,O2Q1WQ1\Q1`Q1aQ1cQ1fQ1kQ1nQ1oQ1pQ1qQ1uQ1vQ1xQ1yQ1zQ1{Q1|Q1}Q!#=g8!#=B/!ws+Y!wS,n!wS6nO1Q2Y!wS+!#=_&Q26Q28Q2:Q1mQ2;Q1[p-0!wE'!s%6g02]5S2nQ2=g02^AS2og02^mS2p!sD%_VS2q!s1%`?S2rQ!s%=g02`^S2sO1O1S2tO1S2uO1S2vO1S2wO1S2x!sA%yO1S2zO1S2{O2S2|Q!t;'a=S2}!s1&f!s-%bG!#FV$2S2~Q!tX$Q2zO2O3S30!s^%!s<'uO2S31!s:1tO2S32!s4'sO2S33O3O3S34O3O3g02beS35O2S36Q!u|$Q36Q2<Q2!#lJ$3Q!#?h,QS3!vT$!s+5!#@$$6O2S38f9g02eMS39Q17O1O4f3!sF&4O2S3:O4f1!sc68O2S3;f9Q!s^,9!sA&!tm$<O4!s9$!tK;7O2S3=!sf2!s2,2!sY69O2S3>!sY;O4O4Q!#B?%Q2B!#Ab6Q!#Ay8Q2H!t3$JQ2KQ!#AZ%CQ1g!x4$3?O4Q2NO7Q!#AR'!t&W!#Bs$!#Ln1!s%hi!#Q$-!s$OS3@O2g04<kS3A!un'EO2S3B!ui&S3C!ula!sz%GO2S3Dg02jiS3EQ2J!t,+F!t,a!ww/!v'%EO1S3G!x#%H!x#Ig04=RS3I!uU\UQ1F!t@%JQ!uU/!scHCQ!t}'K!sc0S3LO7S3M!v?_g03]OS3N!|V$!s+%HQ3JO3Q3KO3S3OQ3EQ!{Fj!wQ$3K!u4+P!sug!v',Q!su`!uy/!w{,!#7L$3RQ3DO3Q3BO3!wH$!~^+!sF&S!v>nR!uG+T!suc!}i,!$@N$!#YE'3!#]i$3V!u-g3SQ3Ag04>!#=z$!#4t$TO2g000S!#4&$3!uJ+W!t9'g04>YS3X!t#7f;O6O8!s$9Q2QQ2TpB212!#Lw$!#M1$!#M~$5i2K4__x2!s4$Ki2L4__x3!s4$Li2M4__x!sP%Mi2N4__x!#Nj$Ni2O4__x6!s4$Oi2P4__x7!s4$Pi2Q4__x8!s4$Qi2R4__x9!s4$Ri2S4__p!#Q%$S!#?}@!#QA%4O2S3YQ1AQ3@f3O2S3Z!#Hv%7!#c-%!sM$;O2!#cM'f:!#cH,f;!#Gv$3[!#Dz$1!#m$%f=f;O2f<O2f9!sl+=O2S3\Q3\!sP09f=O2f:O2f8!sP+:!#_#&f=!s0$f;Q1lO2fE!#S>'!s+e125!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$Sf0!#Ds8u!#Ds5uO!#Ds/!#Qm+!sS$Q1<!sH$1;!s,%4fuO1p,2dlp,3src!sh'!t'%Q1:f5fEfJfOfUfYf]fafefqp,5H_SRC!s-$INLOF!zB$6!#SC$!#Sq$!#TA$!#U`$!#UZB!sR$<!s+$=!s+$>!s+$?!s+$@!s+$!#U9%!s+$B!s+$C!t6-D!s+$E!tN-J!sP%!vU9^!~\%]!vX2^!vX1e!u,$J!#Kv&ig03:SS3^O3!#JK~!#JK'15flO1!u',l!xZ6!sG$!s,$!#JSE!}B0!#G>$2o!#H%%32!#H2&}!s+$!#He'rQ2s!vL%_O3Q33O3S3`O3Q35O2!sk3!sb+32O3!t#'_!s[&a!s[+!#HW+S3b!#HZ&!#FC/2O2S3c!#Gy+!#F=$f3!s624Q3:!#FRf!#8q$hO2S3d!#?G1e!#<Bk3RQ3dO3Q2M!#<2$!#;z3g04?=S3f!u7VMQ3Eg04?aS3gQ!#:0%R!#9k,h!tuBg!sl&!tj'!uw+O7S3i!#9lD!#9d$!#9\$!#9T$Q!#8F/6Q17f3!#7]%j!#71/3f4O2f1O2f!#uR-f2Q1K!sB%!{X-f2f2!{N+!#6YFS3k!#Z:$s!#5$$!s,$:Q15fsO1fHfcO!#4a$!#4g~!#4gM!~Z0^O1Q!#4P7!#[N&!#4T0n01!#X`$20101f0O!#cV$!#5]$!tv%G!tR%!#\&1!#Z|+YO!#a{+Y!#\733l!#49+!sP$S3m!tl2YO1Q3l!th2G!#6>&\Q!#69$!y%%!#[|']!s=&rQ2^O1!x>%S3n!s7$`O!#\q'a!sM$S3o!sH%Q3o!sH$c!sY'g04@D!#`d@T1y!t`$Ti2U1x!s1$US3p!t`&3n!yJ$!#^:$US3qQ2f!t1$gO1!#|>/[!#`_%!wq,!s8,!x-+4f\!#7b-\!#7b05!sD%!{u$rO2f7!s]22O3g03<dS3s!sz0]!sz/]!sz3]!sa&O2f2f0O1O2i2V2B!{1%Vf0O1Q3r!#:Y~!#:Y+4fk!ty/k!ty3k!ty,!#:MW!#:D2vO2S3tO3S3u!#9n&1Q!#[\$!#:H73t!#:Q31!#:}%!#:E5!#:B1!s+&:f2!#Y[,1!#:Y%3O2S3v!#:0Cg04@e!#88Y!#:>-wO6!#:@`B!sw2x!#;7n!#9F$B!#;79!#P3^B!srKO!sH+!#<H93hQ3xO7!#MwJ!#;14S3yQ1!#;43!#o~$S3zg03;O!#4c%!sA%4!sA&{!{v'8Q18f4f2O2f5O2f3!#KZ'6O2S3|Q3Y!#;_+5Q1Kf6f7!|^,f8!#;X8!#KEIS3}f0Q15fr!#;j$r!#;j%4frO1fGfEfbfffjO!#:`$!#IY~!#IYO!#5%&!t:-!t9%11!t<'!#;63!#v^%!#:V-5!#vp&!#:N+!#<8%1!#<81!st%!#NF,1I!#x=$!#5;&V!#5;0M!#x[&!~p$~eQ3~Q2VQ1;!#xN'!#r^0!sA$!#v%&!#xi4;!#sO&!#xi>!#=b&<!#sg&!s2'!#wY2;!s;5S40!$9v4!sm$!uL-!#xf-!t#$Q40!#Pb$[!#xf;W2E!#R6$W!#xf/;!#{2'S41!#s:$2dQ!#vK$;!#<A%f1O3S4!#U<'!s='O3S43!ub,\O!#vK9<!#;j$!#vK7<!#rU$!#vK<<f`!vA54!vA5`!vA2!v9%`O1Q44!#F'-!#vO5<!#Q?%45!uv&lQ!#tV'!si$!#tV-!s7$!#tV~!#tV2!u^2o!u^%S46!ua2oO!#tcgQ!#=|5!#Q9'{!xQ%!s<%!#sa%Q!#s22yO!#rs'xO2O3O!#=d+S4!t''47!#=pD!s+/=f:!#=|,3Q!#rJ53>!sJ0:Q38O4!s/%!sv5;!sR3<!#r#9:O2!sQ3!#q|N!#bG+!sH<!#nv`3H!#l71!t<B!#fKC!#l6`!#Sr3H!#?as!t00D!#m;+!t0$!#gpJ!#lcD!#l6a!#AW%D!#CX&48!suc3A!#ogl!#kX+UQ!#kK$!t#3!#j09<!#j0Z!#C74!s+$N!s+$O!s+$P!s+$Q!s+$Ri2X5__x1!$,-$X!s+$!#iOC7Q1Af0Q1lO2Q3ZQ3[Q3YQ1>Q3[!#6%$f<!#5t%Q!#Cy-6f>O2f7O2f5!#6R+!s@$<f=O2!sD$!#iA+?O2S49Q!s%%!#hx$!s9$:Q4:fF!#D'C!s+M!#htZX!s+$!#hz4!#9?1v!#;:$;!#;z3vO!#i/1;!s9$15!s,%4!s,%3fvO1p,3dst!#i$&:!sd'4;!t:$f4fEfJfPfRfZfffjfnfrp,5H_DST!#i1&O!#CV$!#i%~!#i%h!v\2_!#<u&<!v\2_O!#i3=45Q!#i-~!#i-0<fmO!$Wr5m!#A_7!sQ$!s,$!#i8R!#gb3!#gC02!#T\24!#<;,!s2-!#=e$!#T`DQ3L!#:>oK!#g2>Q!#eLY!#cv$;ftO1!w?,tO!$cU&Q1<ftO1fHfX!#d$~!#d$_!{0%!{E8!#I'&!{I1!#d$EW!tR%Q!#d$8<!$F},<!$Fh54=!{35Z!}='>!tv2ZO1Q4=!tr2!#K^&41!}=%3pQ3qQ42Q1rQ43O!#b>-;!#a8'!v/,!s8,!vD+;!#aB%!te2]!te'?!sf/!#aO&S4@O2f<!sj22O3Q!#bF/;!#h5$!t&3^!t&'A!t&/^O!#bS4Y2B!#~k$Yf0O1Q4@!#3~~!#3~+;!#v-%!u-2l!#3~2<!sN%!#3rB3yQ!#Xi$<!#mN$!sv's!|]-;fs!#Xs%Wf[f_!#Xs~!#XsYY!#XsA!|%4!#Vh%!{?/<!$KK'!{7+!#Xs9!st%!#Xs-J!#X=$!w[3W!w[3L!#Xe&3O2S4BeQ4!tb/I!#Xh$!#Ya&XO!#Ya1X!|058!#ng%Q1I!#o@%!$k93Y!th7Y!th,!sQ+L!#[l'!s;-M!s;7N!s;%!$k92!tO&!s5%J!t2+!$k9+1!u`,ZO1Q!$SQ,1M!#mv6J!#mv%!u32\!vu5\!v9:!~Z$I!#38$!v95]O1Q!#3K$!u{-]!u{7!s;6N!s;%!u{3]!u{1]!u{44!tN,^O1Q!#3o-L!#8O$2O3g04A!$_d%!s+$!sF$!$X#&AgQ2V!#eR$!%N:$BEQ1O!#]/2OO3i2Z1z!{1$ZQ2!#tC$OO2Q1Mf`O1f4O6!uB,`!uB&S4CeQ4Cg02o2S4D!vk0a!vk%a!vk9a!wq7a!wq'S4E!w+0a!u_&S4F!w/0!s>,G!w20a!tn+H!w50!t/$S4I!w8,!s8&JO2S4KO2S4LO2S4MO2S4N!#\H~1!vJ0o!vJ%o!vJ+!#CvF!#[`'3`!#qU1S4O!#D62c!#CX%S4P!$+G_3SQ3E!$%T%!#o4%!#Re3!#CyD2MQ3S!#Cn%!$@&&!#CaN!u{,!vd$f1!$%@$0!~E/8f1f2!#mQ$!#O,:f0Q1:Q1I!#M\,fKO4!tD$!#D4~!#D4N4DQ4EQ4N!zI~!zI'J!zF$46!z=I!yz-!yjE3h!#I=+h!xX_0Q1K!xG%O3S4Q!xn13O2!x[@!#Rj%Q1J!xY$G!xY~!xY[FQ4M!xY~!xY'L!#3y$2!xYC!xS-2@!xSDw!xS,w!xSCS4RQ17Q3z!x1,!x'2S4Sf0Q1L!wr$FO!sj%!wr~!wrTGQ4L!wr~!wr'M!wrG4RQ!vM%M!vM$J!vM~!vM[HQ4K!vM~!vM'N!vM%O!#4tE!#;m9!#XU&!$A8`M!#Wl/S4!#l[+4T!#5XH!#5O0!#uO$!|:%f!#5>7f0Q1OQ1N!xp$EO!sx%!xp~!xpTIQ4J!xp~!#Cn+oO1!#^rK1!$5`Cw!#9c$U!#vb&uQ!$j4$!$5]7!sM/!$65+aO!$5]8S4V!#vnD<f5!#`6,!s2-S4Wf5!#`r15Q3v!#`P&!sk/c!sk3!s\3!$ImgM!#DL+!#=R$3GO2S4XQ3?!#DW5!#9=9!$dA83eQ3F!#t]n?!$J[$!$_l$EQ4X!tnJ!#sDd2KQ3d!t<4O!#qubQ!{=24QQ1>Q!$5j&f5!#VI%!#K@,8f4f5O2f6!$5y/7O2S4YQ4YQ27!#p$^!$5Z$!#ng3!#HB+fKfR!#nK$O:!uW$!#eQ~!#eQO!#4R~!#Q0%!#4RQ!#3/@!}},c!~</!s+%:!#3F:!#3+4!s+%v!sW;f5Q4W!#3+o3VQ3H!~yM!$%FaO!$#~}!}ut!#L_/!$Td%>Q3jQ3{!#{{34!$@v,3|Q3|!}qe4;Q!#y9%!#yk$!#MQ0fVfZf^fb!}o~!}oV!#:a$!s$%i2[2FL!s>$[i2\2LF!tZ$\i2]2A!$$s$]!tf21!%;I-^2S!we%^i2_2AI!s2$_!sX=!t8$]!s+$_i2`2ZO!s2$`i2a3B!$%q%!%LF$V!sk?0!u[$012Y!sLCi2b2B!#iH$b!sR+1!sR;c2B!$nH$c!sREd2B!zd%d!sREe2B!{>%e!sREf2B!$pF$f!sREg2B!$q$$g!sREh2B!$p<$h!sRC!s+$Uo").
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
    destruct MM as (SR & CUR & OPRE & (junk & OROOM) & MI & ST & UR & INB & FRR & WRS & DLC & HP & ALLOCINJ & ERR & AUX & PR & HD).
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
    assert (ALLOCINJ' : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d) by exact (allocinj_cells_frame_out m m' _ d ALLOCINJ MU WM WOUT).
    assert (ERR' : rw_cells psegs m' RERRNO [C4 errv]).
    { eapply rw_cells_img_frame; [exact ERR| exact MU| exact WM| exact WOUT| unfold RERRNO; lia| unfold RERRNO; cbn; lia]. }
    assert (PR' : rpres LB sp0 (ZcStmtDU.zcX dst dl dlc 0) m0 m').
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
    destruct MM as (SR & CUR & OPRE & (junk & OROOM) & MI & ST & UR & INB & FRR & WRS & DLC & HP & ALLOCINJ & ERR & AUX & PR & HD).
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
