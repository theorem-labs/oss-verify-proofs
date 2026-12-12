(*                           (                      ; planner               's written             , released by
                     ,                                       ): C5 DUA relabel of the UNREPLAYED 11-15 ASan text (tree
   a1) D17b/D6A/TfA_7.v:         's hand-over base (relabel_a1 + repath_a1, md5                                 ) below this header, with the
   SPEED edits of the note at its end. RETARGET: the pcs are `waddr! (AddrA.f_<function> + 0x..)` forms; no other image value in the text.
   Statements: the 11-15 statements with module paths renamed only.
   SPEED EDITION (    ; SUPERSEDES my plain edition         , whose SLOW row it answers): side_closer's
   alternatives in the order of the goals each closed in a profile build (9,7 first; under `solve` each
   alternative closes a goal or fails, so the same goals close). Statements unchanged. *)
(*                     (                    ): r2 port of         D17b/D6A/TfA_7.v by           's relabel_a1 + repath_a1 (base md5         ); no hand edit; otherwise statements and proofs as 11-15. *)
(*         (ASan trees.c,          ): _tr_flush_block on the dsl ASan image, part 7: detect_data_type's ends (+0x1aa8:
   Z_TEXT, +0x39c: Z_BINARY), the store of strm->data_type behind its shadow check (+0x3a0 .. +0x3ac), and the whole
   phase +0x84 .. +0x3ac over            's dt_st (the twin of its dt_phase). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 MemFill RomRead TreesRod BitsLib BuildTreeLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel TreesTab BuildTreeModel GenBitlenModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA StackA ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym RtCellsA TreesApi6a TrApi6a TreesRod6a TreesRodA6a DeflKitA6a TreesApiF6a FrameA TfA_1 TfA_3 TfA_4 TfA_5 TfA_6 BtA_25.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import BtTac6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require TFB6u_1 TFB6u_3 CompressBlk6u_1.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_TfA_7 () := KReplay.lz_vm "#%'lC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tP/!vP4Z00C<!tLT4D17b3DUA3Tr23D6A5TfA_12FI!ssl32KR!ssl42DR!wM25Logic2eq00C8!wEUPropExec4getrK!xsD!z0>1Z!z%/!tj-4True01C!t'@4BvWfC9!u7T2E1:SymEx2Expr2zw!v=83and00C56Stdlib6ZArith6BinInt1Z2le!uN@1!s`>t!sB<3pow!uHY7BitsLib2B!yQh6Segs6a8s6a_segs!szg;TreesRodA6a@trees_rod_clearA!ulY6MemRel9!s7$_out!~/m3GFB!tc`6mapped!xZ=sub!vumApiF6a;TFB_FRAME6a!~9V7StoreOk9mem_growsK!#7g:4list02!#8/;4prod00K!sFA1!t-B1!{2hFrameA;fk_keep!y=q2GK!#6\9x00I!yVU4LibA5ExecF7mstepsF!#7Lamkst!~qn7s6a_romC!#=Oq8set_str!t#t>cset_data_type!t,s7ds!u,%!#32^4cell!#30<add!t,Y8DSLayout6p!ts$!|}<3nat!#<z3!sE21!~K=bool00!trY9!#<z$Tac6reg_inK!t5A2!#;g`3BRH!vkb8dsl_SIZE!snb=p_pending_buf!#3M8or!vv[!yq&;sub_franges!vXa6BR_out!ukb;dsl_scalars!sqb:dsl_arrays!~4f9TreeM!s0$tree_len!toc9dsl!xQ$AC!#E97not!{S<!#M8&!{U[!uD$em9!v>%_fcK!#5Or!vD$id01!z^`5cell!x-q4toff!sxp5tsiz!#91f6ZIface7arr_getC!wZxfc!yJidl!tnydl!zJ|2!t$|3!#=5;>pow_pos_nonnegI!#R/<!#P]<:pow!sf&!#Ro72eq!#<n=:comparison!t2>7!sL%eI4!sG&9micromega:ZM!s1';!s\%!vY$!#Z_=!#Hn$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE2!sIE!tbE3Op2!#M{>!uq$1!vX<8B!uJ&C!yI@CZ!sT$Checker_sound!#CKA1!sxA=!sx0C!y]<4find!#<J78eq_ind_r!#4qr?ds_dyn_l!#4y%!t-{d!t-z=ds_bl_!t+'!#Rgk7fi_shzSC;!sxa7ShadowA4shz!#evg7TrApi6a6ubt_S8!uhm6tfa_ub!#6n;6modulo!w%ntfa_am!w%e!#Et$A8amem_rng!tqtF!sxm8tf_sp_hi!ulk:HIGHMEM_LO!xzrrSC!#[7_3!wQkBtA_1>bt_shz_rng_div!#6C59SatDivModCZ_mod!#?g%!#?n'!#=5C8!sJF5!#:CH3!sqF3!#?T?!#;TI5!{SrrSs!#ZW<div!yzsI!|ipa!#]R$!#hUq9fb!s~$6a!#:\r<cs!#`Y,!v$qlast!y3rlen!#<PsT!yhsM!{xsMs!#>Cj9s!s-$_of!#Ck76!#Ck$!u6g9!t@%Sym=!tB+_!}uj!#?h&9ub!#iY$!#?knfi_al!#CNm4GALL!#|g@;bv_unsigned!#9MBdiv!#9MC!#7j+3!#JU+5Lists7ListDef6Forall02I!#\ZX!#h2$8sidecond!#e&[!sn'c_denot!#ihb3mkEC!#k;;app!#jqcNoVa!#_EW!y5&6U7TFB6u_13tfF!ufdF0'K!x0i5!snY!$+$,4expr0:!snj3!snj2!snj1!w-j1K!$9V?5Instr;branch_!sX$2!#76p6sh0_rd!#DNE6!#Y%D7!#|9^3rdnC!wdc2ed!#lbC1!$=j:?!s<26BvBase=bytes_le_to_Z!#6BB1!#5R_9scs!#5Sh=!t^%_of_rev!#c}73an!#mv[!t7,7pins_okI!|hi0C!w#:3nth!zAE4!se,7Classes?Relation!s6&;reflexivity!sTEBPreOrder_R!s]&e!#KX;;le_preorderK!#guF2!{Wevv!x/c8vb_goals!#fC;3nat00!#K4e;LmatchModel8pb_range!#az~e_fc!#`r~!t+h8TreesTab>bl_!yS$_bound!y3d3vf!~=d8f!y4&!#3-crg!so$!#E:_6region00K!slg!$D5<7div_mo!$>^=mu!$2q<=mod_pos!x5&!sM@neg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!#ln?!#t3/2!#ZwC5Psatz!#>>7!sO8!sxL4!#7u=3Pol!$KcA3!t6K5!sOK7!vVN1!#AiE7!#:ND5!#zo75False!#M^a7flat_ok!#Lq<s!#3jZ!|V'sok!t/@fst!#BKJ>Riscv!sE+8store_ok!#3}b>symex_!su+!wX5;Zify!#>Z+w_iff_rev!w`3Peano2le!#{S7!sk/5mkre!~|=6of_na!$Pu34Znat5Nat2Z6inj_le!t5B7!tz&!sMB9and_morph!#wq8!ud%fl!smB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!v`Eapp!v`=to!v`$!#:yb!#:0%!#:yV!#mo,6acc_in!ska<rng_acc_litZ!uOY7!uO%F7accs!|H\!sl'8run_accsC>!uNU!#^;773FXG4Walk2sC!x&c;entry!$a~$!#4-;6length!v#a<symexF!$&W%!#6,^9sym!$d$%1!#A<`s!ut$!#A<b!sl&!tZa!uK-!#:M`3run!$g6=N00!#df@5bv_eq!#;x`reg!|H]!vu+_reg!#GUdchanged!sndsr_pi!$GSZ!uJ&5sr_i!#>jainv!vyc4s_pc!sh`9mem!#YV^!v-+_log!$`RVCatExec6wbytes!#\xRZ_to_le_!sc$!$?q9x!$_~h!#ul,tep!#8Su<BR_!$\D&!$h/Y!$RZ&;BR_st_other!w[^D!#8}$_!w+0!#}Tl!$jz$C!$jz2_wr!utZRomRead<wr_ok_!yh&!sq`:!sq%refl!|-Z!$PE$@!s7$_out!te'!zPl2GC!ti`>!ti,refl!|S9or!#k-h!$'=-:BT!$lk&!tC<!$T[`:in!$\:'!$mu\<!wx%!$mx$!t^`?cell_write_same!yia!$^h,_here!#;_b:!$cV$_sub".
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

(* a shadow byte by sh_rd, a tree entry through the function environment, else BtTac6a's (cells / cell) *)
Ltac tf_read_hook :=
  first [ sh_rd
        | lazymatch goal with
          | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
              lazymatch v with
              | pb ?tt ?i =>
                  match goal with H : cells sg m ?P 4 2%nat ?len (arr_get tt) |- _ =>
                    eapply (CompressBlk6u_1.pb_read4m sg m P len tt i a H); [lia | lia] end
              | arr_get bl_order_a ?i =>
                  match goal with H : cells sg m ?P 1 1%nat _ (arr_get bl_order_a) |- _ =>
                    eapply (bytes_read_at sg m P _ (arr_get bl_order_a) i a _ H);
                      [lia | pose proof (bl_order_bound i); lia | lia | reflexivity] end
              end
          end
        | bt_read_hook ].
Local Ltac symex_read_hook ::= tf_read_hook.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.runConstT}.

Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp : Z).
Variables (buf : option Z) (bufp len last : Z).
Variables (RNG : footprint) (L : ABase.alayout) (LB : list ABase.ablock).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation SP := (sp - 112).
Local Abbreviation TM := (p_strm p + 88).

Hypothesis HH : TFHa F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB.
Local Abbreviation FI := (TfA_1.FI F mem0 mem S p PBL sp L LB).
Local Abbreviation KR := (TfA_3.KR S sp bufp len last).

Let HLb : BRH F S p PBL := tfa_L HH.
Let Hcf : call_frame F mem S PB PBL sp TFB_FRAME6a := tfa_fr HH.

Local Ltac acc_by H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lia].
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw ?A, _) =>
      lazymatch A with
      | context [_ / 2 ^ 3] =>
          match goal with H : rng RNG _ _ |- _ =>
            eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | Z.div_mod_to_equations; lia] end
      | _ => match goal with H : rng RNG _ _ |- _ => acc_by H end
      end
  end.

Local Ltac side_closer :=
  try solve [ intros; cbn [TFB6u_1.tfF]; first [apply pb_range | apply bl_order_bound]
            | change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia
            | assumption
            | rewrite ?szwrap_small by lia; lia
            | change (2 ^ 3) with 8 in *; zcond_close
            | cbn [TFB6u_1.tfF]; symex_read_auto
            | sh_rd
            | sh_sep
            | symmetry; apply zw_u
            | cbn [TFB6u_1.tfF]; bt_vfix; first [assumption | lia]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ => rewrite H; first [ f_equal; lia | reflexivity ] end
            | symexF_acc ].

(* EVar 32 S, 33 last, 34 stored_len, 35 buf, 36 SP, 37 strm, 38 data_type mod 2 ^ 32 *)
Definition dVB : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2); (34%nat, 2 ^ 32); (35%nat, 2 ^ 64); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63);
   (38%nat, 2 ^ 32); (39%nat, 2 ^ 64)].
Definition KPA : list (Z * expr) :=
  [(9, EVar 32); (18, EVar 33); (20, EVar 34); (21, EVar 35); (23, ELit 2147450880);
   (8, EAdd (EVar 32) (ELit 5912)); (24, EAdd (EVar 32) (ELit 2047)); (19, EAdd (EVar 32) (ELit 2506));
   (2, EVar 36)].

Local Ltac run C fuel dirs rds pins pv X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in dVB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs C fuel dirs rdv pinsv vbv NoRegions pv NoVals (TFB6u_1.tfF X) F0' RNG
           (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

(* open an FI memory: the state's cells and bounds, its zero shadow, the footprint's ranges *)
Local Ltac open_fi HF :=
  let HB := fresh "HB" in let HRC := fresh "HRC" in let MF := fresh "MF" in
  pose proof HF as HF'; destruct HF' as (HB & HRC & _ & MF & _); unfold mapped, TFB_FRAME6a, BT_FRAME6a in MF;
  let HS' := fresh "HS'" in let HPB' := fresh "HPB'" in let HD := fresh "HD" in
  pose proof HLb as HL'; destruct HL' as (HS' & HPB' & HD & _); unfold dsl_SIZE in HS', HD;
  let MS := fresh "MS" in let MP := fresh "MP" in let Hsc := fresh "Hsc" in let Har := fresh "Har" in
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & _ & _ & MS & MP & _); unfold mapped, dsl_SIZE in MS, MP;
  let TLc := fresh "TLc" in let TLd := fresh "TLd" in let TDd := fresh "TDd" in let BLc := fresh "BLc" in
  let BLd := fresh "BLd" in
  pose proof (arrays_fc s6a_segs _ _ _ TL Har) as TLc; pose proof (arrays_dl s6a_segs _ _ _ TL Har) as TLd;
  pose proof (arrays_dl s6a_segs _ _ _ TD Har) as TDd;
  pose proof (arrays_fc s6a_segs _ _ _ TB Har) as BLc; pose proof (arrays_dl s6a_segs _ _ _ TB Har) as BLd;
  cbn [toff tsize tree_fc tree_dl] in TLc, TLd, TDd, BLc, BLd;
  replace (S + 212 + 2) with (S + 214) in TLd by lia; replace (S + 2504 + 2) with (S + 2506) in TDd by lia;
  replace (S + 2748 + 2) with (S + 2750) in BLd by lia;
  let HSZ := fresh "HSZ" in
  pose proof (TfA_1.fi_shzS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH _ _ _ HF) as HSZ; unfold dsl_SIZE in HSZ;
  let HS8 := fresh "HS8" in pose proof (ubt_S8 _ _ (tfa_ub HH)) as HS8;
  let HAS := fresh "HAS" in let HASu := fresh "HASu" in
  pose proof (tfa_amS HH) as HAS; unfold dsl_SIZE in HAS; pose proof HAS as HASu; unfold amem_rng, SHB, HIGHMEM_LO in HASu;
  let HAS' := fresh "HAS'" in pose proof HAS as HAS';
  let HAF := fresh "HAF" in pose proof (tfa_amF HH) as HAF; unfold TFB_FRAME6a, BT_FRAME6a in HAF;
  let SH := fresh "SH" in pose proof (tf_sp_hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH) as SH;
  unfold TFB_FRAME6a, BT_FRAME6a, HIGHMEM_LO in SH;
  let HRS := fresh "HRS" in pose proof (tfa_rS HH) as HRS; unfold dsl_SIZE in HRS;
  let HRSd := fresh "HRSd" in
  assert (HRSd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1))
    by (apply BtA_1.bt_shz_rng_div; [lia | lia | exact (tfa_rSs HH)]);
  let HRI := fresh "HRI" in pose proof (tfa_rI HH) as HRI.


Local Abbreviation DR := (TfA_4.DR p).
Local Abbreviation PRP := TfA_4.PRP.
Local Abbreviation d0A := (TfA_4.d0A F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation probesA := (TfA_5.probesA F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation allowA := (TfA_6.allowA F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation dloopA := (TfA_6.dloopA F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).

Local Ltac post_kd HR Hfr :=
  lazymatch goal with
  | H : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
      exists R; split; [exact H|]; split; [unfold TfA_3.KR; bt_regs_of HR Hfr|];
      split; [unfold TfA_4.DR; bt_regs_of HR Hfr|]
  end.

Definition sC : cfg := CFG TFB6u_1.FBv [] [EVar 1%nat]
  [(addr! (AddrA.f__tr_flush_block + 0x3a0)); (addr! (AddrA.f__tr_flush_block + 0x3ac))] [].

(* +0x1aa8: Z_TEXT; jal +0x3a0 *)
Lemma li1A : forall regs m1 m X,
  FI m1 m X -> KR regs -> DR regs -> 0 <= bufp < 2 ^ 64 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_flush_block + 0x1ae4)) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f__tr_flush_block + 0x3a0)) : word) m s6a_rom)
    /\ KR R /\ DR R /\ getr R 13 = zw 1
    /\ (forall r : reg, reg_in r [13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK HD Hbufp. open_fi HF.
  pose proof HK as (K8 & K9 & K20 & K21 & K23 & K18 & K24 & K19 & K2). pose proof HD as (D10 & D12).
  pose proof (tfa_strm HH) as (_ & Hps0 & Hps1 & _).
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  run sC 8%nat NoDirs NoReads PRP [S; last; len; bufp; SP; p_strm p] X.
  post_kd HR Hfr. split; [bt_reg1 HR Hfr | bt_fr_weak Hfr].
Qed.

(* +0x39c: Z_BINARY; on to +0x3a0 *)
Lemma binA : forall regs m1 m X,
  FI m1 m X -> KR regs -> DR regs -> 0 <= bufp < 2 ^ 64 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_flush_block + 0x39c)) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f__tr_flush_block + 0x3a0)) : word) m s6a_rom)
    /\ KR R /\ DR R /\ getr R 13 = zw 0
    /\ (forall r : reg, reg_in r [13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK HD Hbufp. open_fi HF.
  pose proof HK as (K8 & K9 & K20 & K21 & K23 & K18 & K24 & K19 & K2). pose proof HD as (D10 & D12).
  pose proof (tfa_strm HH) as (_ & Hps0 & Hps1 & _).
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  run sC 8%nat NoDirs NoReads PRP [S; last; len; bufp; SP; p_strm p] X.
  post_kd HR Hfr. split; [bt_reg1 HR Hfr | bt_fr_weak Hfr].
Qed.

Lemma BR_set_strmA : forall m X c, BR6a F mem0 S p PBL m X -> BR6a F mem0 S p PBL m (set_strm X c).
Proof. intros m X c H. destruct X. exact H. Qed.

(* +0x3a0 .. +0x3ac: strm->data_type = v behind its shadow check *)
Lemma dstoreA : forall regs m1 m X v,
  FI m1 m X -> KR regs -> DR regs -> getr regs 13 = zw v -> 0 <= v < 2 -> 0 <= bufp < 2 ^ 64 ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_flush_block + 0x3a0)) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f__tr_flush_block + 0x3ac)) : word) m' s6a_rom)
    /\ FI m1 m' (set_strm X (cset_data_type (ds_strm X) v)) /\ cell s6a_segs m' (p_strm p + 88) 4 v
    /\ agree_out [(p_strm p + 88, 4)] m m' /\ mem_grows m m'
    /\ KR R /\ (forall r : reg, reg_in r [11]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_TfA_7 ()) [] "#/i_p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18!s2%9O1S1:O1S1;O1S1<O2S1=Q1<g003LS1>Q!ss&!sU&?O1S1@pB1000S1AQ1Ag003ng005NS1Bg005lS1Cp,1Fp,4mem0p,3memp,1Sp,1pp,3PBLp,2spp,1Lp,2LBf3f2f1O<g0079S1D!sR%!sH$4bufpp,3lenp,4lastf5O6g008FS1Ep,1pf6O2g009SS1F!u,%9mS1Gf7g00:nS1HQ!v4$;QS1IQ11!u}$1!v$+JO1S1KO1S1Lg00;oS1Mg00<KS1NQ15Q1LO2dO3!t0$<nS1Of3O1O3g00>2S1Pg00>MS1Qg00>iS1Rf4!sP$?GS1Sf4Q1I!w;/TO2O2Q1PQ1QQ1R!uQ&O2S1UQ1S!s5&g00?cS1VQ1T!sd$!w^$WO2S1XO2S1YO2f5Q!v|S9f8f7O<f6!s`T:f9f8O<Q!u`$@@S1Zg00AAS1[!uR'!s%/1!s+1!s//!s5+!w6$\O1!s$/S1]!s,%^!s>1O1S1_!t7:1Q!sT7`!te=!s/%]!sZ3!s^%a!v50!v//f:f9O;!uw%BUS1bf:O1!s5%D6S1cg00E=!vb:O5S1df;f:O3!sX%FKS1ef:g00GOS1f!sO$g00GlS1gO2S1hQ1g!sR'IHS1i!sc$!yJ%cg00JMS1jg00JmS1kQ1BQ1BO2S1lg00KMS1m!s9%Q!t$&!v&41!{_/n!uv/oO2S1pQ1oO4g00KmS1qQ1lO1S1rO3S1s!yA%f;!tk$Q1i!s6+2g00LMS1tg00Md!u~6O4S1u!yc$!sZ&:O4O2!s$,g00O1S1vQ1=!s%$vQ1A!s%$Pg00OKS1wQ1[p,3RNGg00PSS1xp,2fxf?Q1HQ1;!u[1!z:5!zX5!s/%4O1S1y!ut%z!y%7{!s51|Q1MO3S1}f=g00QTS1~O5Q!t['1!t[4!t@+!sn120!sn%21f0Q1~O5S22O4!vs$!}QR>f0g00RgS23f<g00T@S24g00U_S25f<O1f;!w$$!}s&W7S26Q1[!s\$X9S27g00XVS28p,1pO1!u1'!v&$S29O2S2:g00Y\S2;Q!s%'g00Z;S2<!sK%=O1S2>O1S2?f;O5!ze%Q1jQ1lQ!zK+2:!t%$7O1S2@O4Q!yh$2Af=f0!yd'!s2$!{L%!#8IA1O6S2BQ16Q15O1S2CQ1Fg00ZZS2Dg00[:S2Ef0Q1jQ2C!wY$5!tK$yO1!w=$Q1qQ2CO1O3S2F!z:$\AS2GO3S2HQ1FQ1<Q1Gf3f1O2S2IQ1GfAf1O2O3!#;5$i201rpB1120!{%/i212m'pB0121O2i221R!s3$2O2f0Q1ZQ1[Q1_Q1`Q!#3n><f;O;!uz$bf=O1!vk'df>f=!vG&ef=Q!#3&+Q1i!sB$!~}&Q!}\+>!}\2>O2Q1tQ!}=1=!}=1!tG&>!tG/?!sp+ef>!tG2?!s|%!tG1?!tG2?!tG7>!tG/Q!~W7Q!~R-!|p+CQ1}fA!|A$Q!|A[Bf0Q23f@Q24Q25f@O1f?!|2+Q!|,&Q2:Q2?f?!{6+2AfA!zj-A!zj'2BQ2CQ!yO+!yF%E!yF/!yA5!y;'!y6/bf@!w</BfA!w<+A!w<2BfA!w<5B!w<2B!w<7A!w<1!t;'C!sd+efB!t;2C!sp%!t;1C!t;2C!t;7B!t;,!xOMGQ1}fE!xOaF!xO%D!xO&DO1fC!xO;C!xO/E!xO-E!xO@I!xOU!w0$EfD!w0+E!w02FfE!w05F!w02F!w07E!w0/!t&$F!t&2G!s_%!t&1G!t&2G!t&7F!t&'!x2MKQ1}fI!x2aJ!x2%H!x2&HO1fG!x2;G!x2/I!x2-I!x2@M!x2UefH!vw2JfI!vw5J!vw2J!vw7I!vw'p,3HLbg00\!#8f%!v5/!v\&!#JL'1SO2S2JQ1QQ27p,1Sg00]cS2KO2S2LQ!#JQ+!#H<'nO1S2M!#=A$NO1S2OO2S2PO2O2S2Q!t+/g00^kS2R!#>I$O2!t3%Q!s7'!t_&2S2SQ!sf'T!#?=$`8S2U!sU$LQ!sf2S!u&%O2S2V!sS&RS2Wp,1F!u8&!#CB04O1S2XO1S2YO1!sl%IQ18O1S2Z!vu%!sc>!#C|-!s2%yO1S2[O1S2\O1S2!#Io%S2!#JT+2Q1T!t#A1Q!sU02@O3!sR+!v:13!x@%S2_O2S2`O2S2a!|FMPQ1}fN!|FaO!|F%M!|F&MO1fL!|F;L!|F/N!|F-N!|F@R!|FT2QQ2a!sv$TQ2`!v/MTQ1}fR!v/aS!v/%Q!v/&QO1fP!v/;P!v//R!v/-R!v/@V!v/U!u~%PQ2VQ2_!v/MXQ1}fV!v/aW!v/%U!v/&UO1fT!v/;T!v//V!v/-V!v/@Z!v/UVQ2_g00a[!#GMHWfVfJ!#LC&b`S2b!s^/fW!sU'fVO8!sK%ckS2cQ1[!sB%fV!v[$g00e5S2dfV!#T|&fLS2e!sM'p!sM&Q1c!tY-fW!#=Y'!sr$Q2K!s7,!~p4!#\z$gUS2f!vB$@!sl'0O1g00gnS2gQ1?O1S2hO3O1S2iQ!sQ'fYf1O1Q!s?%!#KC&31x!vq$3!vq/!wS&!u|1X!u|+W!u|$Q!uw%!s=$fW!uP%2dfW!#EN$!um%X!sV&!um6X!u\+X!um3X!um7Q!u@/Z!u@4!u;5!{nM]Q1}f[!{na\!{n%Z!{n&ZO1fYO!{n:Y!{n/[!{n-[!{n@_!{nU!x01Z!x0+Y!x0/[!x0$Z!x0+Z!x0/[!sV$Z!x07[!ww+[!x03[!x0D]!x0H!tq'\!tq$[!tq+[!tq/\!tq$[!tq7\!t`+\!tq3\!tqD^!tqD!yyMaQ1}f_!yya`!yy%^!yy&^O1f]!yy;]!yy/_!yy-_!yy@c!yyU!wf$^!wf$]!wf+^!wf/_!wf$^!wf7_!wU+_!wf3_!wfDa!wfF!t\$_!t\/`!t\$_!t\7`!tK+`!t\3`!t\Db!t\B!yBMeQ1}fc!yBad!yB%b!yB&bO1fa!yB;a!yB/c!yB-c!yB@g!yBUdfa!wQ/c!wQ$b!wQ7c!w@+c!wQ3c!wQDe!wQD!tP'd!tP$c!tP7d!t?+d!tP3d!tPDf!tP@!xyMiQ1}fg!xyah!xy%f!xy&fO1fe!xy;e!xy/g!xy-g!xy@k!xyU!wE$f!wE$e!wE7!#Rr&efg!wE3g!wEDi!wEB!t;3h!t&+h!t;3h!t;Dj!t;>!xXMmQ1}fk!xXal!xX%j!xX&jO1fi!xX;i!xX/k!xX-k!xX@o!#]@U!w0/j!vw+k!w03k!w0Dm!w0@!sk$l!s|3l!s|Dn!s|<!x+MqQ1}fo!x+ap!x+%n!x+&nO1fm!x+;m!x+/o!x+-o!x+@s!#]:Vn!vq3o!vqDq!vq>!si$p!siDr!si:!wZMuQ1}fs!wZat!wZ%r!wZ&rO1fq!wZ;q!wZ/s!wZ-s!wZ@w!wZWr!v^Du!v^:g00hPS2jQ1[ftp,1Sfsg00iXS2kfEO6g00k2S2l!sE$!#aJ+l5S2mQ2kO1O2S2nQ2@Q2=g00mGS2o!s>$g00nZS2pQ1Bg00olS2qfsQ2k!u<$7g011DS2rQ1[fu!tD$tQ2kfFO6Q!t:%uQ27Q2nQ1TO2!t+%Q!t#&Q!sz&12LS2s!s^$!sz%Q!su%v!su$ug013dS2tfG!sz+v!sz$!#_e$2mQ2t!#`,&!t0/t!t0'Q2sfuQ2t!t''!v@$w!t'$vg015>S2ufH!t'+w!t$/u!v6%v!s~-u!s~,qfvQ2u!u'0x!s~$wQ2ufI!sy+x!t~$v!tp3!sp-s!sY$!vq+6XS2wQ1TQ!#e[$xQ1SQ1R!sf$S2y!#e\$!sB$!s?&2PO2!xz%S2z!s/'{!sN&!s\%|g017@S2}g017\S2~!t,%f1O3pB0000i242Ha!zL$4S30Q2|Q2}!t9'!t-+!z&$4S31Q!to%1WO2S32Q!td+1W!td+1X!td+3!{m&S34!t#&!tO%1W!tO,!tI'5!tI0!sk,!tI'6f1g018@S37g018ZS38g019@S39!ue'O2Q2yeS3:O1S3;Q33f4Q!s3%<Q2zQ1BQ1qg019aS3=O1g01:MS3>Q!s3'mS3?Q1Bf1O2S3@g01;KS3AQ1B!sE$;iS3Bg01<MS3C!s;'=8S3Dg01=WS3EQ3Eg01>7S3Fg01>WS3G!{P%?BS3H!s1&eS3I!tX$3O2S3Jg01@HS3K!s9$I!#hq0KO1O1S3L!#hc%3MO2O3g01@kS3NQ!sx$!s+'JQ!si02Q!s\,OO2O3!sE'TO2S3PO3O4g01ARS3Q!z7$B2Q!uJ&Q3FO2S3Rg01BTf0f2Q37Q2Dg01CFS3SO2S3TQ1F!s9&ff0f2O2Q3SO3dg01DR!t4$Rf1O3O4S3Ui254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!y&$8!sr$F!|7$7f0Q3MO2!~`%f0Q3O!~Y&O3!y7$8f0p,1SO1i297__arith!sz$9i2:7__sat17!s7$:i2;!s7&5!s7$;i2<!s7&4!s7$<!s='=!s=&6!s7$=!se%!ta+p,1S!tc$S3V!#4H,!th+S3W!wu$E1S3X!wl$W!s_$!~z${f0!~q&1!$>n-!s%+8O!$2/,O1S3Y!#66'EOS3ZfzO1O2O7i2>1z!vM$>f4Q3Vf0!#4,'zQ3V!t2&!sd'Q3Zfy!s_%Q2xQ2{Q30Q31Q32Q34Q35Q36Q!|G$Q!|@-!|-$Q!|6&Q3@Q!{z&Q3B!yL,DQ!{f$Q3FQ!{\$!zW:!$5y4!s%%7O1S3[O1S3\O1S3!$</'S3!#pi%S3_!{-%!{_D!sW+`!sW%!{T$Q3QO7Q3RQ3U!zI%!z=%!z4%!z+9_!z+/`!z+:!yy%!y/%!yL%!yX/!yM>_O2S3a!yM/!t1'S3bO3Q!yH&b!yH,}!yH52MO1S3c!ue%d!y7+FoS3ef|!xV%!y2&5Q3a!y2-|Q3a!y2'!s_&Q3ef{!y2~!y2G!$CM11Q2XO1S3f!{o/g!s/'h!y#J!sW+i!y#ah!y#/i!y#shO2S3j!y#/!t1'S3k!y#,k!y#+p+01@!y&/3]O1S3l!xu+HOS3mf~!xu3j!xu-~Q3j!xu'!s_&Q3mf}!sZ%g01Imp,2rc!#H3Ddsp,2ra!#H=%3buf!$<I6!#IH$!#H]'p,2HHp+01A!uC%~f|OFg01K?S3n!uY'!#Bs$KO4g01LL!tG'g01M_!tj~!tj%OBS3oO3!wq%g01O0S3p!t_%ZO2S3qQ1RO3g01OP!tZ~!tZ'g01PbS3r!v0'2f0Q!s4&!$$u5!|N%!$Ls1O1S3sO2S3tf1Q3tg01R3!u0~!u0'Q3r!$/?%2g01SE!tA~!tA+1PQ1Qg01TXQ1hO2Q1Q!sn$!$/&/2[O1S3uO1S3vO2S3wO2S3x!ts$Uk!x@~!x@-W<S3y!sD+!#TF$g01X>!s:-3sg01YWS3z!z:-{Q!$1^$1R!s7&|!s4&3qO2S3}!#Gd'000S3~!#7z/!#I;$!uj$40!#I;+3v!#I;'3w!#I;'4!#P~%S42!#I;/3v!#I;343!#I;/!sk,!#I;%44!#9E841f7!#Hx$45Q2zp-0!#9U@g01ZHS46!#9Z6g01ZlS47!#9v8!#:5?!#9/$RO2S48g01[PS49Q3J!#8|%S4:g01\7S4;!sk7f3O6S4<O7Q2gQ3EO1Q4:O8!#9Y@i2?4__p!#Fn$?S4=!up'!$61%f0O2S4>f!$5D%1Rf1O2S4?!vs-8!s+$?S4@f0!$7]+Q!~D$4AQ2PO2S4Bp,1SftO3!#:=$i2@!#FX%!#:H$@!#:NFi2A!s[&8!s7$A!sa%i2B!s=%20!s7$BQ3{Q!z,240Q42Q43Q!xn=Q!xg$!xa3g01\[S4!w3'!#?BF!x$$]9S4D!x>&!v$%E!#>1A!{]'sO2f!u?%!v9N!v-/!u{%g01]`!#3G~!#3G%O6Q!#3D&Q27g01_2S4F!#8a$!$=B-!$Z,$4GO2S4HO2S4I!#9%3!s%D1!s%?2N!#9Y,4J!#9l2!s$9S4!#RA$4L!#B9$1fQ4F!s+$A!tm$3O!{U$MQ!u&%NQ4IO2!s@,O3g01_O!#:^~!#:^'!w''!vTE:!uZ3O!s/'PO1S4QQ1f!wBO!#P%12Q1\O1S4RO1!s$GQ4QO2O3p+01F!$XFBp+01LO6Q1P!#cV%1Gp+01M!$X1+3[O1S4S!$\K$4TO2Q1Op,1SO1!#dJ%!s]912!s`&UO1S4V!se&W!se&!tJ$!shB2YO1S4X!s`&Y!s`&3len!s_B3fO1S4Z!s_&[!tA'bufp!tAC!u$$\!s`&]!s`$Q4LO1S4^!s_=2!t9'_!sW%!$Dt6!x7'2!$gM1S4`O2O1S4a!tg@4RO1S4b!t6&c!t634JO1S4d!sp%e!v;A!y`$f!sp&g!sp%3aO1S4h!#Fs%!s\4T!sT&i!sT%1pO1S4jO!$8|3!#lCIp+01PQ1}p+01!$Eq`p+01!$Et$!t~%24Q25!s1$O1!{@%!#lU8!sB%!#lX+!tX$!#l[+!s5'!#l^;p+01!$F1T!vz/OQ!|YBPQ!|;EPQ!{}DPQ!{gEPQ!{Q$!{I7PQ!{;$!z\7PQ!zF$!z,7PQ!yo$!yg4PQ!yY$!yQ7!sg1Q!usFQ!usEQ!usFQ!us=Q!us=Q!us=Q!us:Q!us9!|DPT!|D&R!|DdS!|D+Q!|D,Q!|D%!$L::!sB%!|D1R!|D1R!|DCV!|D`S!y-FT!y-ET!y-FT!y-=T!y-=T!y-=T!y-:T!y-;!se1U!uMEU!uMFU!uM=U!uM=U!uM=U!uM:U!uM7!{SPX!{S&V!{SdW!{S+U!{S,U!{S%T!{S>T!{S2V!{S1V!{SCZ!{S`W!x`EX!x`FX!x`=X!x`=X!x`=X!x`:X!x`9!sc1Y!u$FY!u$=Y!u$=Y!u$=Y!u$:Y!u$5!z`P\!z`&Z!z`d[!z`+Y!z`,Y!z`%X!z`>X!z`2Z!z`1Z!z`C^!z``[!x;F\!x;=\!x;=\!x;=\!x;:\!x;7!sa1]!tZ=]!tZ=]!tZ=]!tZ:]!tZ3!ymP`!ym&^!ymd_!ym+]!ym,]!ym%\!ym>\!ym2^!ym1^!ymCb!ym`_!wm=`!wm=`!wm=`!wm:`!wm5!s_1a!t==a!t==a!t=:a!t=1!y&Pd!y&&b!y&dc!y&+a!y&,a!y&%`!y&>`!y&2b!y&1b!y&Cf!y&`c!wP=d!wP=d!wP:d!wP3!s]1e!sx=e!sx:e!sx/!xHPh!xH&f!xHdg!xH+e!xH,e!xH%d!xH>d!xH2f!xH1f!xHCj!xH`g!w3=h!w3:h!w31!s[1i!s[:i!s[,!wfPl!wf&j!wfdk!wf+i!wf,i!wf%h!wf>h!wf2j!wf1j!wfCn!wf`k!vn:l!vn,p!z}%E!us$+01m!w\5n!#_K,XO1S4k!#\B%lO2Q1OQ2:O1S4m!t22!s\-!#d0$n!s\&o!s\&7Q4FQ2:!#gR%pQ4LO2S4qO1S4r!xVQ21!xV&o!xVc20!xV+n!xV,n!xV%m!xV>m!xV2o!xV1o!xVB23!xV_20Q!wR$!wJ321Q!w4$4rO3g01``!#{h~!#{h+b3!t1%!w6<2dsO7!ve+!sO%!vi%g01cMQ25!sJ%1O1O5S4s!vf$!#|#$!%E-%O2S4t!s=&27!s=+Q1oO2!#vA%u!t/$!%&u%:Q2@O3S4v!sZ$e!tA-!s=$w!sR$!%-0':O2S4x!t&4IQ2]O1S4yO2S4zp!%-F&4{!sd-S!sd&|Q1QQ4z!$OL'!sP%}!sP+!$$i$2:O2!sO&!#3L$S4~Q1PQ!$/s$!ts/4S50Q3r!s4&2S51O2S52O2S53O2S54O2S55O2S56O2S57O2S58O2S59!|WP6!|W%24!|Wd5!|W'23!|W+23!|W$22!|W=22!|W124!|W0!s5$!|W@8!|WT4sQ59Q1PQ4tQ58!vMP:!vM&8!vMd9!vM+7!vM,7!vM%6!vM>6!vM28!vM18!vMC<!vMU!vD%PQ4uQ57!vMP>!vM&<!vMd=!vM+;!vM,;!vM%:!vM>:!vM2<!vM1<!vMC@!vMU!vD%PQ4vQ56!vMPB!vM&@!vMdA!vM+?!vM,?!vM%>!vM>>!vM2@!vM1@!vMCD!vMU!vD%PQ4wQ55!vMPF!vM&D!vMdE!vM+C!vM,C!vM%B!vM>B!vM2D!vM1D!vMCH!vMU!vD%PQ4{Q54!vMPJ!vM&H!vMdI!vM+G!vM,G!vM%F!vM>F!vM2H!vM1H!vMCL!vMU!vD%PQ4}Q5!#E9PN!vM&L!vMdM!vM+K!vM,K!vM%J!vM>J!vM2L!vM1L!vMCP!vMU!vD%PQ4~Q5!#RxO2R!vM&P!vMdQ!vM+O!vM,O!vM%N!vM>N!vM2P!vM1P!vMCT!vMU!vD%PQ50Q51!vMPV!vM&T!vMdU!vM+S!vM,S!vM%R!vM>R!vM2T!vM1T!vMCX!vMT!vD$g01dj!$J<~!$J</!%uw$lastO2S5:Q1Q!s5&!$9t,5;O2g01f=!td~!td63lenO2S5<Q1S!s4%!$=g,9O1S5=O2S5>O2S5?!tp$g!$;O~!$;O$!xG$p+02W!zc$p!|e$F!#Ke%+02W!#Kd&f3!x:%ha!$=3~!$=33!#O#%g01j2!tG~!tG4g01kD!#XF$5@!yR+3g01lVS5AQ1BQ5@Q1!sW,f0!sL,!{i$>f0Q4qg01m2!sn$!$C^-4q!sy0nN!u;'Q!$WB+Q3p!#QP+2ZO2S5B!$WB&od!#3<S^p+02]p+02\!~L$O=!~k%g0215!sc:O5S5C!t,&+02]O3Q!%]8&!s6%!#et&cQ!sN/^!sN2^O!#9PPc!#6%%a!#6%cb!#6%'`!#6%+`!#6%$_!#6%=_!#6%1a!#6%0a!#6%Be!#[2T!va1`!va2aO2Q1<!#3S%2:g022DS5DQ1;f0O2S5EO2S5FQ1SQ5EQ4zO2O2S5Gf2f1fPf1g022nS5HQ!#_r&5I!#Yd&:O2S5!$Vs&!sB%K!s4'pO!$UA+000S5L!$Vp54GO2S5M!$Vp+4GO!$Vp&!sv%N!se'O!s/'P!$Vs/4G!$Vs35Q!sH&5K!vb-4S5R!$QA&!tJ$!#6/$S!tJ,5=!tJ+5>!u4'S5T!s/'U!tG05=!tG5V!$X</!sk,!tO'W!$RX<z!}e/fhO3Q!$Z^'5BO2S5X!tU'Yf2!$Xi$5ZQ33f5!s3&[Q41f8!s3&\Q5Tf<!s3&]Q5Of?!s3&^!$kq&!$YE3g023_S5_Q1BQ!${>$!xv$`f1Q!$Sw%O4S5a!$S|'!$Yd8Q!$Y_W!$kq029O2S5bO3S5cQ49Q!${g%2!#<q'd!$Yx&5e!t#A5dQ4D!t,34yO2S5fO3S5g!so&O7S5h!$ZF+!u99!t;O5c!uB'@O2S5iO3S5j!t;-k!$[PDC4__x!~D%C!wx'!#cW%f0!vB&lf!v-$mQ1Sf1!s?%4y!#3,$!sS,1!sS&n!x?%oQ1Sf2Q27Q5n!tm&p!~Q%q!zl-!$\5$Cf0Q!#3/$DO2!z`+fCO!$\#'D!$[3$3!u3%Di2E!s7&!$|%$Ei2F!s7&!$oq$Fi2G!$[f%!$YG$Gi2H!s7&!$|~$Hi2I!s7&!v6%Ii2J!s7&!t4%J!sN'K!s=&!$\o$K!sv'L!t@&!$ZV$L!tF'M!s=&2!s7$Mi2N!s7&!uC%N!u#'O!s=&!tL%O!uO'P!s=&!tt%PO2O2i2Q2Hx!wi$Q!s+$3Q1<Q5G!%6d'p+02d!%6g;24=S5rg024^S5sg025fS5t!#Ar%cg026lS5up+02eg0280S5v!xt$jQ1Bp,1S!s0'!#Ey%!s3%!#DI$!s?&bufp!s3%Q1!s/'!#i#+!sK$!#;q$q!~?%3!s$/g028MS5w!s0$9TS5xp+02bO1g02:\S5yO4S5zO3S5{g02;`g02<hg02>0S5|g02?8S5}Q!&1>,!s%|?O1S5~O1S60O1S61O1S62O1S63O1S64O1S65O1S66O1S67O1S68O1S69O1S6:O1S6;O1S6<O1S6=O1S6>O1S6?O1S6@O1S6AO1S6BO1S6CO1S6DO1S6EO1S6FO1S6GO1S6HO1S6IO1S6JO1S6KO1S6LO1S6MO1S6NO1S6OO1S6Pg02@@S6QQ29O1O2S6!#;:$S6SQ4L!uC$<O1Q6QQ1RO1O4S6TQ1jQ!y4$AHQ2Gg02BP!sF'!sN/UQ1qQ5sO1O3S6Vg02CB!y`'!#G-$Q2:f;Q5IQ!#<x15MQ5PQ5QQ!#;f'5SQ5UQ5VQ!#:OLgO3S6WQ5YQ5ZQ33Q5[Q41Q5\Q5TQ5]Q5OQ!#9p+!$~c<!#9I::!#7A'!$fiAQ49Q5c!#8l&6X!#6dBS6Y!s_$>!#<Y&nO2S6Z!#5^-S6[f0!#5Q+nO!#3E$!#4k$D!#3:$!#3h$!#4,$!s+$H!s+$I!s+$J!s8-K!sJ-L!s\-M!s+$N!st-O!t--P!w|l!wiH!wf2!$k4QQ4DQ5i!$j|H2@O!$j|0!vn~!vn7w!#SG&2Q3cO1S6\O1S6]O!%?n,!s4$!%?n%VQ1T!s7$S6^!#F\0!#DH/6]!#DH2!#DE/!sb0124!x90!%07/!xE$!x9/!xQ/5Hp,1S!#GL$6_Q2JQ!#HJ+I!#HJ16`Q5HQ!$jV&6a!sN'MO2!s\-N!s\3b!~P?kO3Q5Yp-0!$wCC!~5:g02DWS6c!#DtN4<!#BaAjQ49!#Cm&LO2S6!#DY&O7!sz<!$wd84O6!t:Fg02E;S6eQ1BQ3PQ10Q3u!#7%$f!tG+!$xP,!u3F!sr/6\O1!%3c'!#4zB!s+$?i2R4__p!#Df$R!we,2UQ1Pf1!#DA$Q5l!#D$$6g!vE$O2Q1Pf2Q1QQ6gQ3w!#Dp&QQ5p!zn3!$yV%!s+$R!$yY$!$s@p!s%5!$p@&!s$]S6h!$&'$5J!#7q+LO!#Ez$!#4%$!#3cki2S!#DX%!#Em$Si2T!s7&!t8%Ti2U!s7%4!#5R$Ui2V!s7&!#GK$V!#8?~!#8?4!}sA!#O6U!#Nu$!#<w,i!sVEDQ!#M7,!%<7EP!z]$lQ5lO2S6jQ1SQ5lQ6g!#Xq$!%<1$!$2-+1S6k!si$!#9^~!#9^3O:Q1vQ3>!&&O$6lQ6l!u/$FQ1>Q6lO1g02E^!#C,%d!$:T$g02F^S6mQ!#Ip$fQ!#Ikyb!#Ik8Q5wO3Q!#Ia$cO1Q5yO4S6nQ6SO2!#32$1!#E|&O4g02GbS6oQ6lf0O2!#b[&g02HDf0O1Q6mQ6n!#E|'2O3O2i2W2bs!x7$WO2eQ!#L_+Q5zQ6TO4eQ5rQ5sQ5{Q!#FT+Q37Q!%0[%!#ch%6m!sW$!t&'S6pQ6pO3!sx4UO4eg02IAS6q!s}%O2O6O6g02IbS6r!sS/1jQ5sQ6TQ6VO3O4S6seQ6sg02Ji!sa$!t$'dQ6nO3!sU'U!s^,!#HR'O3S6tf0O4Q!t0+d!v&$tO4S6ueQ6ug02L7S6v!$<A/gQ4TO2S6w!$r^<2gQ4WO2S6x!$id0S6y!sP6YO2S6z!$aa/S6{!sO6[O2S6|!$ZP0S6}!sP6]O2S6~Q4^O3S70!sG6_O2S71Q4aO3S72!sG6cO2S73Q4eO3S74!sG6gO2S75Q4hO3S76!sG6iO2S77Q4jO3S78!sG6lO2S79Q4mO3S7:!sG6oO2S7;Q4rO3S7<!sG5!$E5%LQ1MO3O2S7=Q1O!y@$!v8$7>Q2}O2S7?O2S7@O2S7AO2S7BO2S7CO2S7DO2S7EO2S7FO2S7GO2S7HO2p+01HQ6vQ6yQ7Hp+01D!s4${Q7Gp+01@!s4$}Q7Ff{Q6vQ70Q7Efw!s1$2Q7Dfs!s1$4Q7Cfo!s1$6Q7Bfk!s1$8Q7Afj!s1$:Q7@ff!s1$<Q7?fe!s1$>Q2}p+02_Q1MO4!s$9!v&,!zE$Q!#4;'g!#4;zc!#4;Dd!#4;&7IQ5}Q6JO1S7JO2!|/1!{z$Q6mQ!sL&KO1S7K!sL4z!sL1LO1S7L!sL4|!sL1MO1S7M!sL4~!sL,6Q!%+@$7N!sL371!sr-|Q7J!sR$`O1O2S7O!sT43!sT7d!sT%P!sT45!sT63_!sT%Q!sT47!uL1NO1S7R!sL49!uL-!sD5;!t@06SQ7NO2S7S!sO4=!t;02;Q6OO1S7TO1S7U!sT&2}!#oE-!s$/S7VeQ7Veg02LRQ7I!}O&jQ1k!#9]$MZS7WO2S7X!&f9%7WQ4SQ7JO4Q1jQ!s=0VQ7K!s=6XQ7L!s=6ZQ7M!s=6\Q7N!s=52ZQ7O!sT6bQ7P!s=6fQ7Q!s=51TQ7R!sT6kQ6!s=7nQ7S!sk6LQ7UO4Q1qQ7X!|]3!s$,S7YO3S7ZeQ7ZQ6vQ1PQ2JQ1Sp!%Ob6!s%~!s%H4P!#IUC7[!sIC!s$AS7\O1S7]O2S7^!#jZ%PQ5:!&{%$!#53$TO2S7_O2S7`!sF'!$&k-IQ7[O1S7aO2S7bO2S7c!sM&!&{p-!v{&7\!tD%dO2S7eO2S7f!sS'QQ1RQ1pO2S7gQ1SQ1pQ!tf%hO2S7i!sM&4tQ1S!#6G+!sH%jO2S7k!so/!#67$2S7lQ1S!s3$Q!to%mO2S7n!sQ/g02N!%aT$<Q5wQ1RO4S7oO2S7pQ1SQ7oQ!t|%qO2S7r!#;B%sO2S7tO2S7uO2S7vO2S7wO2S7xO2Q6vQ2JQ7^!#bRzjO3S7y!#LND4=Q4@f0Q!%K|$p+02[!#n~&!#H{,!#`S~!#`Sp!ujF!#Z2Z!#YnZ!#v`'4EO3S7z!#Wo22N!#Aj${!#OH+!#XaG3JQ!%N6'!{J%|!#Pb&7}!#X_H!%R`'!#XK&f0!%O%$7~!&aM%!#v;$!t,$80!#X84f0Q2J!yP~!yPEO4Q6vQ7`Q7xQ6vQ5:Q7_!yd~!yd4!|P+5;!#5d%fS!|P~!|P~!|P~!|PcJ!#c@+!$>k+81!|?YP!|4'82!|4W!$9E,!|-+1T!#a=6f0Q5:!y'~!y'E!|'&cQ7w!|'$<Q7b!|'~!|'>?!#>I$fR!|&~!|&~!|&~!|&fD!#9F/19O!#j7,!#9CVaO2!|2+3!|2VSf0Q5>!#95,aO2S84!|09<!y0~!y0D!|/&fQ7vQ6vQ1UQ7e!|/~!|/=1Y!$G1&+031!|3~!|3~!|3~!|3r;O3S85!|1_d!|1+!|-Z!%?E$!|-&d!#9591U!y+~!y+H!|/&iQ7u!s/$gQ7h!y@~!y@~!y@%!xPA!xJ$6hO2!#z\$O>S86!xi&!#I<%!#?j$oO2S87!&-{2!#TL5U!#SU588O2O3!&/>+!%tu/!$1:E!ta+87O3S89!zFYQ1QQ6hQ1ff0Q27Q1oQ88O2S8:O2O2f!%uZ'Q1ff!$}q$S8;!zd:3x!$OF$+01c!#Fy~!#Fy~!#Fy~!#Fyd!$%g,!y@I89Q4DQ!#Ow'!#FfY!$${$Q1SQ8;Q7]!#4S:!y_&!xs$Q!yW%S8<!y&~!y&F!#4f%kQ7tQ6vQ4tQ7jf^!#=q~!#=q3!y=X!#VHH87O3Q49Q!#V2'S8=!y/+!#USD!ti$!#UE%!%1++8>Q!#U90!$=1-m!$=1~!$=1:!x3&nQ7!#r5$lQ7m!#B|~!#B|<Sp+037!#ON$+037p+032!#5B~!#5B~!#5B~!#5BA82!#4p,!#Jz[!&V=%!#Jp9!#f[&37!ws~!wsH!z~&rQ2}!s/$pQ7qg02Oa!}7%g02PO!s1+QDO3Q7oO4Q37Q38g02QiO2O4!#z&5!#hi1ROS8?!#y|%h!#y|zd!#y|De!#y|&8@Q6JO2S8A!#94%AQ7!$ha+!#l6&8?Q8@Q6KO2S8B!sO&B!xJ'!sO6LO2S8C!sO&C!#Q\$!sO8MO2S8D!sO&D!#Hz$!sO8NO2S8E!sO&E!tr>OO2S8F!sO&F!sO=7TO2S8!$e=%8G!tr=2;Q7TO1S8HO2S8I!sW&I!tz'!#xD4S8JeQ8Jeg02SSQ8@!w_$kg02T\S8KQ1BO2S8LQ1mQ!s4$Q6JQ7]O4S8MQ1jQ!s@0KQ1TO4S8N!s@4LQ7aO4S8O!s@4MQ7dO4S8P!s@4N!t6&Q!s@4O!s@&R!s@37T!t6&S!s@38H!t6&TQ1qQ8LO1S8U!#wF38VO2S8WeQ8WQ6!{T%!v|'!zG%gQ!%8k$S8X!vx&X!&0j$2S8YpB!&o0$P!s_9!$6}$!sd%Z!sd&Z!sd+[!sd%S8\!sg<=!sb%!$LI%8]!sb+^!sb'_!sb<>!sb%`!sb&`!sb+a!sb'b!sb<?!sb%c!sb&c!sb+d!sb'e!sb;5~!sb%f!sb&fQ4f!sb%g!sb'h!#u'$8iO2S8jO2S8kO2S8lO2!$#S$U;S8mg02VS!sy$!v`$2Q8YepB0123Q6vQ8\Q8l!xT$mQ3Z!sM0[!sM/_Q8k!sM'e!sM0^!sM/bQ8j!sM%g02X3!sO0a!sO/eQ8i!sv'm!sM0d!sM/hQ2}!uB%YQf0O1Q8g!sE'!#7$0!vd2g02ZlS8n!#7#%j!#7#zf!#7#Dg!#7#'o!{h+p!xB&p!x~&!{e98nQ8o!{c1q!s_&q!s_G!{[&r!sZ&r!sZG!{S&s!sZ&s!sZG!{K&t!sZ&t!sZF!{C'u!sZ&u!{C&!sZ&!#6i0S8veQ8veg02\1!x@&i!x@{e!x@Ef!x@&!#6#22<Q4Q!s=6!$ci%!sB8=!s=9>!s=9?!s=85~Q4fO4Q!#7<12S8weQ8wQ6vg02]:S8x!$Bv%hQ8oQ1mg02^BS8yQ2Dg02_HS8zQ!$el$1IQ11Q!&E2%8{O3S8|Q2GO4S8}O4S8~Q1PQ!su3Q!sp$Q8zQ6PQ29Q4yO3S90!s^%91O4S92!s^>90Q3SO4S93O4S94!#51$95!$&u$!yR%4!{e$QQ27Q4pQ8{O2Q1XO2!#HM%!$\D@!$'5UlO3S96!#H`;2zQ5^Q5!#D[$!#H`4!$yN$!$b&%f!s6'!s+&`f2!$yZ+!s2/O4!#I>C!#QZU!#]:$!#Q`%I!s+$[O2S97Q5bO3S98!#^5&!$x_'!t3\!#o[/!&MN&!#_>+!&U0-O8!t>f97!t%3!v$MJQ6dO3S9!#`<+!#LjGC!x`&6Z!$b&'f2O2S9:!$dP/9:!zu&27f!$PX%!$bM/!#M8,C!#U+,Q4pfBfs!$ZI/!#M1~!#M1,g02`NS9;Q2:Q2ZO2!$w|&BQ2ZQ1RO3S9<O1S9=!s<':!$Tm$`oS9>Q2Z!%hN%2ZO2S9?O2Q3p!s6,@!%1Y+g02aLS9A!t6+!$j;%!sN$!#8z,9@!sB%9@!sB$!v]'g02b3S9C!se/!to%2S9D!se$!s7$!se%QQ9@!sB$!se/ZS9E!se+9<!uF&9?!u\$!sM+c@S9F!sM6@Q2:!sM'!s[$!s:$1BQ9;p!&b='9GQ!vG'!s;%7Q!vC'!sK-HO2Q3q!v9,S9IQ9A!sG-JQ!v0%3}Q1SQ3q!v$0S9KQ9C!sT-LQ!uw/3!#6-%!&k+$!s\-MQ9E!s\-N!uR-H!uy-S9OQ9!t|/P!sO,3qp,1S!sP,Q!sa$B!t:$BQ9;Q4M!vU&!yD'4M!uz/!sF'S9R!y?%!s6+S!v+,Q9A!sn,!y//S!y/&S!v,0Q9C!sU,!xw/S!xw&S!u~0Q9E!sU,!uw+R!uw-Q9F!sH6SQ4M!sH,R!s:&!ul%!#96,O2S9T!uu,!s@,!u{-!sU2UO2Q5B!x|/VQ9A!sL3W!v&&5XQ1SQ5B!y%2XQ9C!sY3Y!v-05B!v-%!%@p$!sa-ZQ9E!sa3[!up-U!y30\Q9!u84]!sT,5!uj,!sZ,^!sk$!sC$1Bf5!#YM$Q!'3G$!u=%Q9BeS9_O1S9`Q1PQ4>!#\N$!sD%S9af=Q!sE%b!y#+f8!x~$f8!sL+cfE!sL$!sI,@O2S9dQ1Sf!#3T&fM!sI2HO2S9eQ1SfH!t['!#?/-!$tG:!#?%,!$r|,!s%+jQ3=g02cfg02dRS9f!#L?$e;S9g!y/$?O2Q!s<+d!s-%fM!s-&n!$4D%Q!sS&>O2O3!sU%!s9'=O2g02gL!sX%h5!s;$Z!sY,<!#u1%!%-`$h^O2!#@;&O3!#@=1!#@314!#@3,!s2/!sU1!%;B$3O2S9hf4!s5&4O2!s[1!#@hE7!#@h[!%;6$KO2S9!$|x'!$u=96O6!#@wD!$wg;iJ!trU!%:v%!|-$jQ3NQ4!#BN&O6!#@DH98!''+'g02in!s:$jQ3JO3Q9i!$v/-!#B/^!#AL$97!#o04!vMD!$y_O7!$y_B!x=&8O2!#vfW!%@L18{!|A$49Q!$,4+8!s$%!#CsFi2X4__x!%Pt$Xi2Y4__x4!s4$Y!#j%%B!$yp0!s%,!#3_&3O2f4O2Q9<g02jQS9k!#94%!#8i%7f4Q29!&l1$9>Q2Zf2O2f5!#;O,!#rx$4!#rx+Q1Pf8Q1Qf4!#x`'!sI&!#M-'!sa%!s+8!#EO'!s+$X!s+$!#_k$!${-+8<Q1Sf!#7=$f!%~h+p,2spfSf9fXp+01Fp+02;O!&qx$!#F+$!#EfMi2Z2H!$xb$Zi2[2H!wM%[i2\3H1!s?%\i2]3H!'>i%]i2^2r!#uM$^i2_2q!s2%_i2`3H!&vW%`i2a3H!'?T%ai2b3H!'?$%b!sk'c3H!'?R%ci2d2r!$y}$di2e2q!s2%ei2f3H1!#n`$fi2g3H1!t:%gi2h3H1!sM%h!tr'i2H!uu%ii2j2r!u2%ji2k2q!s2%ki2l2H!tp%li2m2H!to%mi2n2H!tn%n!s+$[i2o2H!tm%o!s+$0i2p1q!s1$pi2q2H!te%qi2r2H!td%ri2s2H!tc%s!s+$Zi2t1!wG%t!#^`%!#KV%Q6mQ8oQ6SO2S9l!%%H'Q!z>$l!yX,O2eg02jnS9!sV$8|O2eQ2Dp-0g02l3S9n!#UK&}O3g02lPS9o!#U4,g02mTS9p!sL-S9qO4Q!sv%9qO2n010!s#$20101eQ8~eQ6vQ92Q95Q6vQ!%S4$4z!t^$S9r!#vjk!#U0=!#ya'6YQ!%:k0sO!#|`~!#|`9S9s!ul~!ul51!#yUV!$$z,!#7C?5g!#70/S9t!$%OF8>!#55%1!%QC$9u!'QV2!$%O/oO2S9v!sk$!#yR~!#yR6!|t6PO2S9w!%Pb$9x!|w,w!uB$!|w&S9ye!{}'0!|u+Q!|p+91O3Q!|k0Q!|f+91O3S9z!|f,z!|f592!|f%4!#{>%1PQ5JQ9rO!%RV'9!vy&{Q!'Pl%2n1S9|!t@+4mQ2?O4Q3SO3S9}!#_^'!zS~!zSn!#@H:!%GP+!#@S96XQ9t!#[bF!zf&4?!xr/f2!xf&~!#=8'2!w-%:!$D]&!#=14!{10fs!$-Q~!$-Q;6vQ9{Q9}!xS~!xS6!%Gp^5bQ49Q5!#D\&!%Gp;9{!%Gh~!%Gh:g02o1!|Z+2:Q2?Q!#7~~!#7~~!#7~7j!#H01!|;AS:1!#7~+5p!#7t3S:2Q!#7h~!#7h:g030@g030kS:3!#qq'2?!}t%!$aZ%!%D9$:4g031ES:5!#q>%:3g031jS:6Q1Qg032J!sg+!s_'!%7:%!$bI&Q2?Q2@!s<&!s{%7O<!}%~!}%r81!}%$!%QsC:4!}%IS:!#GE$!#=#o<Q1PQ!%qd'27Q2:Q:6!%^B$:9O2S:!$M5$7f1g032lS:;!#;Y&:!%fJ%1O2S:<O2S:=Q1SQ:<Q::O2S:>O2S:?Q1PQ!s?+!t-%!x:%@O2O2S:Ag033SS:BQ:=Q:>!sR31Bf!%RT$3Q2@O1S:CO2S:DO2g034<S:EQ:=O1Q:5!#Pd&S!sY/!s4$!z<$EQ1Sf1f0O2O1i2u1y!sH$u!sN%S:F!u,$<!z'&:<O2Q::Q:Dg034ZQ!#Qm/!s%$27!t50!s18!sJ$Q1B!s{%g03!%};$!s1%cQ27!t^&4O2i2v1m!s]$vi2w1n!s1$w!vJ$:!{g':O2Q:9Q:Cg036G!|d&!uT&6Q:6!tT:8K!uK'6f0O!%x7&3!|k&:7O<OBS:GO<O6f0O4Q:A!|pl!#y$1oO3!#7,H!#x}5!%s-C5k!#70'5h!#WbHS:H!t='PQ!%o[&!%Ih$S:I!s;$!%oC%9u!#?q/!#Uv'S:J!%o8'E!%o87!|}-!#7D~B212Pi2x3Hx!#3Q$x!xV&!%m^%O8!$1}&9y!s+$!#FE%Q!#F@,1OQ9xO1g036lQ1fQ4yQ29O2O1!#FT%O2O2e!#H320O4!#H[43!#H[=3O3S:K!#H[':K!#H[54e!$4-'g037L!$%H/jQ1k!ss%O2S:LQ8}Q1jQ:LQ91!s/'3Q1qQ:L!$,|&S:MO4S:NeQ:NQ5rQ1kQ1kQ7WQ1BO2S:OQ8KO2S:PQ:PQ1kQ!s7$p-0f0!sM+p-0f1g038US:Q!&+R&mQ1<!}<$O!#L<%5up+030!$0Jzl!$0JDm!$0J%f1O2!#5A$f!#3e%y1si2z1kn200112u00012112y12zi2{1a!s?&{!s?'u12w!yR${S:RQ1m!v5%Q1m!v0%!$/1$O4!%N{+S:!u`$:P!sS7PQ29O4Q2?O4S:T!we$PO1S:UO3S:Vg039ZS:W!&3W3Q4q!#>c':6!t:+1S:Xf=!#5,&X!#N&m!#4`1mO3S:Y!#>e~!#>e'!$}q'!#>e;!#B@,!#AY'!%id~!%id;!$%9$4H!$%9-4!#{`$S:ZO1S:[!$%9-Q9>Q4HQ4p!$%%'4HO2S:\!#zh0!sy'5N!#P0+:\!#zh$:\!sB$!#zh-!sU'1S!tJ&2S:]!s`$!s7$!s`%QQ:\!#zs3!s`':Z!u2'p!#zs1!sH4:\!$$b-4p!s:&!$$b+!sU%[!$$_34H!'Uj$!'k\%!uo%^!uo0!sf,!up0^!up&^!up3!t>-!uf/^!uf&^!uf3!sV-!ug+I!ug1!sI6:^!$$O-!sX$B!t'$!$$L&!uh0!$$L+4HQ4N!$$A'!uf%_!$$A3!ue5_!ue&_!xW4!t:+!ud/_!ud&_!$$A6!uc2N!$$A4!ub2_!$$A-4N!s:&1BQ9TQ9VQ9WQ9XQ9YQ9ZQ9[Q9\Q9]Q!#}B0Q9GQ9IQ9JQ9KQ9LQ9MQ9NQ9OQ9PQ!$+'2`Q9aQ9bQ9cfE!#}x/!up%Q5NeS:`!#|h$!#}%&!sA%fMQ!s?+!#|w%!s?&U!s?+!#pa$P!vm$fP!sz+!$=T9!#5jG!'d405Tf:Q3:O1Q2zf=!s0%!$==%!#SE=!#z[U99Q49Q!$95'!#wDG9Q81O3S:aQ49Q:a!#uq+!$gCD!#LB$7f0!%rH$:bQ:b!#bl':b!%6D,:cQ:c!z4&128f0fb!'|G/E!#6D,!#6V$!#6h$!#6z$!#7-^Z!s+$[!s+$\!s+$]i2|3H!'iR%|i2}2r!#EP$}i2~2q!s2%~i303H2!s3$30i313H22!s3$1i323H2!u4$!&47%|i333H!'k@$!&49%^!s+$_!s+$`!s+$a!s+$!#s6%!s+$c!s+$d!s+$e!s+$!+5k$g!s+$!#rf%!s+$i!s+$j!s+$!%jc$l!s+$m!s+$!#rB%!s+$!#r<%!s+$!+6O$!#rC$r!s+$!#q}%!s+$tO:Q!#BxB2k!#Bxzg!#BxDh!$Q^&:d!%ir8O2S:eeQ!s&'5rQ:PQ:RQ:TQ:UQ!#AR'!&0I&Q2?Q:9f?!#A;&9!#A;m!#A$$!#Vkr!tmr!#`[_!#iB9i!#`SF!%s]'S:f!#3_I6jQ!%{Q$6gO2S:g!#3@&Q!%sK~!%sK=!|8>:dQ6PO!#k]$!#`i$!zX$heQ!s&'6q!zX%!%o\&3:eS:i!sw&:d!#Iz%:SQ:VO3S:jO3S:keQ:kQ37Q3>!#Io%lQ:jO2Q1FQ:lg03;kS:mQ1[g03=2S:nQ62Q3!}V$2DQ2GQ1qQ2DO1O3S:!#Oi$>Q7WO1Q6oQ7W!%qk+!}>$!sA%!sS%pg03>HS:qQ1|Q7YQ8Vg03?TS:r!~gxh!~g9O2Q:MO5O7Q!v,%sdQ:sg03@4p,2fxQ1[Q!ui%:oQ:p!tv%Q:Mp+02m!tsui!ts9S:tQ5w!#4]%jO1Q5yQ1|!&Wd%kQ1~g03A?Q6QQ20O1S:uQ1jQ7WQ5}!#fC%!s4+!#Nd&!s9&7R!sB->!sP0?!s4/5~!s4/60!s40!su-O!s/'J!s/&6!t/'!&?m&!sF&S!s/'U!so-8!s}09!s40:!s40;!sp,K!s/'Q!s/'L!s/'M!sX-@!sX,N!s/'P!sF-C!t-0D!s40E!s40F!s40G!s40H!s40IO1Q1q!{Y%3!s$aQ1jg03BHS:vg03CN!$\X%2?!%g&':v!|e%wQ8HQ!$^f$!$p|'!$pk'!$pZ'!$pI'!$p8'!$p#'!$on'8TQ!$`v47d!$`v<!sB8=!s=9>!s=9?!s=85~!s=860!s=9!tX962!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9!wi96!wM96!wM96!wM96@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=%!$wz4!s$c!t8$yQ8|!s/&90!s/-qQ8y!}a%x!sR%q!#dd%8yO2O1Q:xQ1jQ1kQ:PQ7WO2S:yQ1m!s4%Q:S!&O/+!~T$!sq$O9S:zQ6!&n&%Q37Q1kg03DTS:{Q3>!&,~$2S:|!so$!s9+Q!s[$O4S:}!#>-%|g03E]!#;;+3S!#;>%!#=<,Q!#=7$:t!#<%%S:~Q!&/2&8Q:}O3dQ3Tg03F^S;0Q16f0O1Q16f1O!#Rd$FQ16f2O1f1!&id$!$S:$Df3f2O2!s/%1O2O3S;!&XS%!sI,!%CQ$!s/$!&3K+6f3O1!sA$!$Ss&;2Q;1!sB&4O1!t$$!sB&g03G<f2!tJ%f0n20!#iX&12!s-%0i342b2pB0134i352b1!s2$5!#rW$S;3Q!uM4;2pB1134!s+$5pB1!sO$4f0Q1;Q1}Q1OQ1|O1S;5!#|7&|O!&4K&5D!sK%!uO$Q1;Q;5O2O3d!$d6%tf6f5f4f3f2Q3XQ:lQ:j!s+$!#C^&!#MW$n!#MWzj!#MWDk!#MW&;6f0O3i361l!vQ$6f1Q:m!ye7~O7f0O6ON!&qg,Pg03G`S;7Q;6g03HeQ:zO1S;!'?/'2CQ!#p$$2Ef0g03Iig03K1Q7Yg03L9O2Q;8O2O2Q2GO3S;9!w#$<Q1G!yN%S;:!&1h$30!&pE4!tM%M<S;;!#o9%lQ;6Q:zO4!&sE:n!#B_%l!&sE$!s@&f0!&%>%!u;$N@!u;&<O2O1g03OBS;=Q;6!s_$g03PI!sG&>O3!sn$!,SB'B!&qj$!v?/Q;7!x]&o!x]{k!x]El!x]+?Q!wc0!w8+!w/+1!w/8Q!w&+mQ;?!w&@o!w&&m!w&:?Q!vx%Q;=Q;?!sy&!vi9!&xiN3!'Tu%2!'Tu$S;@!&xl]3!'Tx'2!'Tx+2!'Tx$2!'Tx=2!'Tx12!'Tx02!'TxB3!,lV$;A!wG1O!%#G,!v8$!&xo1!z#031!z#{m!z#En!z#+B!z#=!uU3!yv0oQ;B!yv5;@!y_5B!y_/B!sb&!y_3!v802!v8{n!v8Eo!v8+CQ;8f1!v85!xs+4!}9A30Q;C!}9?32!{q%30!}91!&:D&;C!vX/C!sy&!vX1!}1P5!t>&!sg%S;D!}1_4!}1'32!}1+32!}1$31!}1=31!}1133!}10!s5$!}1@7!}1%E!}1P!yq+4!yqz30!yqD31!%1Z&;8f3!yn51Gf6f1O2Q!uR3!yk03!u?&5!u?{1!u?E2!|2+F!~a6D!{/+4!{/'F!{//F!u=%!{/4!v+4!xX$!xd&8!|zB4!v5&6!v5{2!v5E3!v5+G!~U@!'_f%34!~U1!&Do&;G!vL/!#3p$!vL1!~SP9!t<&7!~S&H!~S_8!~S+6!~S,6!~S%5!~S>5!~S27!~S17!~SC;!'6LS!yb29!yb-:!ybB!#32&9!yb{5!ybE6!yb+I!|q6H!yK+8!yK'I!yK/I!u=%!yK2!uY-8!uY&:!uY{6!uYE7!uY+J!|=@!'eV%38!|=1!&M2&;J!up/J!sP%!up-!|;P=!t:&;!|;&K!|;_<!|;+:!|;,:!|;%9!|;>9!|;2;!|;1;!|;C?!|;T!y-+:!y-&<!y-{8!y-E9!#;m&!{^5K!xl+<!xl&!t}%=!t}{9!t}E:!{,+L!zG/L!y]%!zG0!z29!'jO%3!'jO$S;M!u[+=Q1O!#n6$;Ng03QLS;O!sP%4mg03RNS;P!yJ&:!#ZR$!t7$S;Q!$LA+!v]/!t$2!v]+>!v]{:!v]E;!v]+RQ:u!v]+R!u^%:w!v]D?!v]&=!~}1>Q;NQ!vM%=Q4mQ!vH+;!vH-!|1%ef0O1Q;QQ;3Q!#\H&21Q;N!$PR&0!#\@121!#\@+N!#\@/!#9g&H!sM$0Q1MQ1N!s2%O2dO3Q;N!,'|%<Q;N!sQ$!uL9A!uL&?!y'&S!uO+@f0!uN&?!uN0=O2S;TO3S;U!uT&i371bpB0137f1Q21f0O6!t>;@!t>&>!vd1?!v#$!t<$>!t<0<!vd-g03SKS;V!#6eLC!t<&!-<C`p+03B!#6b'@!#6b+@!#6b$?!#6b=?!#6b1A!#6b0A!#6bB!-<[Of@Q;V!v3D!'rh%3@!wI1AQ!-I#'!vD\!'ry'3!'ry+3!'ry$3!'ry=3!'ry13!'ry03!'ry'!-GbBAO6!ve01GfC!#Bo,!'sHGQ;UQ6v!#5#0!{|-!zg$U!vEa@Q;U!vF&>!vF,>!vF%!|n$WO2S;XO<S;Y!vO+!s[$!vP'=O5S;Z!vS0?Q;UO3S;[!vW,!s9$2S;\!v[G@O6S;]!v^3B!v^-C!v^5S;^O2S;_O2S;`O2S;aO2S;bO2f0Q6vQ;YQ;bg03Se!vCU!u7'!vE%;Xp+036g03U7!s;,Wg03VW!-&uG!-:$$!s{$!w?&:Q;Tp!#[M$!$QWwp+01DO3S;c!%'4Tp+01KO!%'7~!%'7:;dQ3XQ8KQ2?Q8K!$B@%2:!$c#'S;e!$oX%012w!vYl!vCG:1Q:2!vC2G!vC~!vC<Q1QQ::!u}$eS;fQ:rQ1?Q;TO2S;gg03WaS;h!#;v-iO6S;j!vw02UQ!+7}$;ep!+7d%!vq0!%`a@!%H^:6_Q6`Q6aQ!'<~?p+01FO3S;kQ5YQ1!$fSY!'<|9!$=<?!&ad$!'XE%d!%_i$;l!$=J&;m!$JfF5dQ5f!%@d$!,5u'!%AV,!te:!t&I;lQ5i!t&4!%^YO!+<k$7~Q5nO!%T%$uf0O2O2!+=,&7f1Q3sO2Q!%&7+Q9~!'F^$1O!$S6'pB!%^b7p,1SfwO!$i8-!{>l!s+$S!s+$T!t|&4A!+>W'::!zg%S;nO2e!{#&!s2%;gQ;iO6!{G4|!{G%!+?`/!{L~!{60!%he:5`f1Q9hO4!{Fw!%HN'5d!y\&!%hG,!%g:&2S;o!{a&p!{a+q!z]Ho!{aX!t&Ip!{a]!s+$X!w@,!{P+0f1!{O-:0!{p4f!s5$7f3!%32$;r!{y+;r!{y@!s+$X!|#03PB!-Na+!%gm1!|2|!{J%::!{J0!{x:!+Iw'!#<;%!%Mo$wfo!sU'ODO4g03Y1!#A3,2ng03ZU!#@H'?!#@H$g03[`!s6$O1Q!$~g:!#:7%!#Md&!#HR$!#pD$2Q5AQ8K!sI3?O2S;sO2Q8KQ1!%#002O2S;tO2S;uQ1SQ;tQ;e!~/,f0Q2?Q!#;='?O2O6Q:?fOf2Q!%#|$!s]+::O2S;v!#ab%!s<+!%#Y$;wQ:BQ;uQ;v!sB-DO2Q:EQ;u!%#4?:F!td$t!#SW%;t!$~g&Q!$|1,;w!#Cv}HO!$|4E:HQ!$z9,F!$z9~!$z9G!s+$x!#B#%!$z2$!'hp&;dQ;jO8!zT$\iS;xg03^7!#I25O4S;y!zb6_DS;zQ!sA&O2!sw%!{|2Q;y!{{5!xO$!z?&!#Of$Sf0!yQ$O2g03`PS;!'@#$Qp,1S!#Kl$Sf1Q2L!#3h'!sd%!~n'!sH,!+S1$;|!sK,1h!sE-7Q1hg03`jS;!&&j%S;~!sw-:f1O2S<0!sU%!zu&<1Q9kO2S<!s3$3O2Q;{Q;|Q<3!s/$~Q<2g03bEQ!sO$!{x&!sj+:O2S<4O2Q<1Q:BQ<0Q<4!sD,!{c&<0!{cBf1f!%6e%!uD$!{`4<1!{`~GO!%+n~!%+n,k!#BlO:IQ!'tY8fE!}+~!}+N!#c2%g03b_Q1!-yO/p,!,Z1$4!s>2!-'52!sF41hQ;}O4Q2A!t'%S<5f1O2e!~902WQ<5!}-$9O3e!}=-!s5$!#:/&9Q1<!'tP-3@f0O!'tP&g03cgQ;sp+03AQ4mf1f0O5!#3G0\eS<6OCQ6vQ;ZQ;ag03d!%,T%!#3,$!#M=%!~x$fO7!sO$[Q;`Q;x!#X$&!#3Y,Q;z!s<'!#3T:2A!#3T4g03f<!t<$@Q1r!u]%!#Qr~!#Qr31!$cz?6i!$c1D6j!{#%!$bv~!$bv;!#>G%2:O2e!vV~!vVS:f!vVE:g!vV~!vVG::Q:@O2eO7!|d-6vQ;\Q;_Q<6!s2$]Q;^Q!'U5,f@!'U2$<7!'U29f@!'U/$<8!'U/1<9!sM3YO2S<:!'U+0<;!sL3[O2S<<!'U%1<=!sM3]O2S<>!'T~$<?!sD3_O2S<@!'T{$<A!sD3cO2S<B!'Tx$<C!sD3gO2S<D!'Tu$<E!sA0iO2S<F!'To$<GO2S<HO2S<IO2S<JO2S<KO2S<LO2S<MO2!#o_%!#c;$A!,LO%!%}1$<f0!vn-pB0137p+01bQ<7f8Q4TQ37!$J~$Q4TQ!+V0%2O!wj$<9Q<M!t&3W!t&5!wQ+!t,,^Q<8f8Q4W!t,-W!t,3;Q<L!t,3Y!t,5!x1'!t+,ZQ<:f8Q4Y!t+-Y!t+3=Q<K!t+3[!u36!xi'!t,,VQ<<f8Q4[!t,-[!t,3?Q<J!t,3]!t,14^!s|/RQ<>f8Q4]!s|-]!s|3AQ<I!s|3_!s|2a!s|/NQ<@f8Q4_!s|-_!s|3CQ<H!s|3c!s|2e!s|/JQ<Bf8Q4c!s|-c!s|3EQ<G!s|3g!s|2h!s|/FQ<Df8Q4g!s|-g!s|/!ss2i!ss2j!ss/EQ<Ff8Q4i!ss-i!ss-O!&_Y2;]e!#lZ$f:f1g03gJf1Q2FQ2FQ3Tf0O5O2i382Hr!t2$!#B3$0!sl3i393HmspB21!'nn%ti3:4__rc!s:$:!sc$9i3;4Hinv!s4$;!%M/$n211100001012!s/$0!#FK$ti3<3Hf!tF%<!sSE=2HR!sR$=!sRC!s+$2!sL'0!sL-123000i3>1e!u-$>i3?5Hacc!uQ%?i3@4Hac!uK%@i3A4Hsok!s4$Ai3B3Hfb!s3$Bi3C3Hv!s3%Ci3D5Hpin!sk%Di3E4Hsc!%'U$Ei3F4Hsc0!s4$Fi3G3MSt!s3$Gi3H3HGm!uK$Hi3I2_H!s2$I!u1+0!uW5212{i3J3HT8!sl$Ji3K4HRT!tK%K!s+%i3L3HRT!s3$Li3M4HATu!s4$Mi3N4HSZ!sB%Ni3O4Hlen!s4$Oi3P5Hlas!tn%Pi3Q3HAT!tb$Qi3R3_H!w$$3R!to?!wt%S4Hasp!sT$S!sTET3HaP!sS$T!w}7!sS1U3HaS!sS$U!sSEV4Hms!y$$3V!sTEW3HFs!sS$W!sSEX4Hps!$ah$X!sTEY4Hps!v]%Y!sTCp!xt1!sL6!}8%Z3D12!sS$Zi3[3D1!t-%[!s`E\2K!s_%\i3]3K19!s3$]!|h+!wp<^3K24!sS$^!}iE_3K18!sS$_!sSE`3K2!#5?$`!sSEa3K2!wA%a!wAEb3K2!v8%b!sSEc2K!v'%c!sREd2K!uU%d!w8Ee3HRI!|f$ei3f4HRSd!s4$fi3g3HRS!s3$gi3h2SH!s2$hi3i3HAF!s3$ii3j4HAS'!s4$ji3k4HAS!~1%ki3l3HA!sh%li3m3HS!~z%mi3n3HSZ!s3$ni3o3BL!tD%o!te'p3TD!s9%p!s9'q3T!sL&!%7O$!~l%oi3r3BL!#5q$r!sX,3qi3s3T!s?&si3t3_H!yr%ti3u2M!~6%u!vlEv2M!~5%v!sREw3_H!xn%w!|[HR!}%e!tG%x3Ha!#:Q$x!sSEy3Hsc!sS$y!{9?212{!tN%i3z3HD!zj%z!t-E{4HPB'!sT${!sTE|3HS!sS%|!sS=i3}3HL!y}%}!vY%i3~2MF!s2$~!vej403HRCpB0140!sSE12HB!sR$1!vd=i423HF!u-$42i433HF!vx$43i445Hbufp!si$4i452Hv!s2$5i463P13!s3$6i472HD!s2$7i482HK!s2$8i492H!uu$49i4:1!sb%:i4;1X!s1$;!tv$vi4<2m!zR$4<i4=4regs!s4$=o").
Qed.


Local Ltac frw a Hr := rewrite (a _) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
Local Ltac frs Hr := eapply reg_in_sub; [|exact Hr]; reflexivity.

(* the whole phase, +0x84 .. +0x3ac: strm->data_type set by detect_data_type when it was Z_UNKNOWN *)
Lemma dt_phaseA : forall regs m1 m X,
  FI m1 m X -> KR regs -> 0 <= bufp < 2 ^ 64 ->
  cell s6a_segs m (p_strm p + 88) 4 (cs_data_type (ds_strm X)) -> - 2 ^ 31 <= cs_data_type (ds_strm X) < 2 ^ 31 ->
  (cs_data_type (ds_strm X) = 2 -> forall k, 0 <= k < 573 -> 0 <= arr_get (ds_dyn_ltree_fc X) k < 65536) ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_flush_block + 0x84)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrA.f__tr_flush_block + 0x3ac)) : word) m' s6a_rom)
    /\ FI m1 m' (TFB6u_3.dt_st X)
    /\ cell s6a_segs m' (p_strm p + 88) 4 (cs_data_type (ds_strm (TFB6u_3.dt_st X)))
    /\ agree_out [(p_strm p + 88, 4)] m m' /\ mem_grows m m'
    /\ KR R
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14; 15]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK Hbufp Cdt Hdt Hty.
  rewrite TFB6u_3.dt_st_data_type. unfold TFB6u_3.dt_st.
  destruct (d0A regs m1 m X _ HF HK Cdt Hdt Hbufp) as (R0 & Hms0 & HK0 & HD0 & Hfr0).
  destruct (Z.eqb_spec (cs_data_type (ds_strm X)) 2) as [Cd|Cd].
  2:{ exists R0, m. split; [exact Hms0|]. split; [exact HF|]. split; [exact Cdt|].
      split; [apply agree_out_refl|]. split; [apply mem_grows_refl|]. split; [exact HK0|].
      intros r Hr. apply Hfr0. frs Hr. }
  specialize (Hty Cd). rewrite TFB6u_3.detect_data_type_eq. unfold TFB6u_3.DMASK. rewrite dl1_blk.
  destruct (probesA R0 m1 m X HF HK0 HD0 Hbufp Hty) as (R1 & Hms1 & HK1 & HD1 & Hfr1).
  destruct (TfA_5.blk23 X) eqn:EB.
  - destruct (binA R1 m1 m X HF HK1 HD1 Hbufp) as (R2 & Hms2 & HK2 & HD2 & Q13 & Hfr2).
    destruct (dstoreA R2 m1 m X 0 HF HK2 HD2 Q13 ltac:(lia) Hbufp) as (R3 & m3 & Hms3 & HF3 & C3 & AG3 & G3 & HK3 & Hfr3).
    exists R3, m3. split.
    { eapply mstepsF_trans; [exact Hms0|]. eapply mstepsF_trans; [exact Hms1|].
      eapply mstepsF_trans; [exact Hms2 | exact Hms3]. }
    split; [exact HF3|]. split; [exact C3|]. split; [exact AG3|]. split; [exact G3|]. split; [exact HK3|].
    intros r Hr. frw Hfr3 Hr. frw Hfr2 Hr. frw Hfr1 Hr. apply Hfr0. frs Hr.
  - destruct (allowA R1 m1 m X HF HK1 HD1 Hbufp Hty) as (R2 & Hms2 & HK2 & HD2 & HS2 & Hfr2).
    destruct (TFB6u_3.dt2 X) eqn:ED.
    + destruct (li1A R2 m1 m X HF HK2 HD2 Hbufp) as (R3 & Hms3 & HK3 & HD3 & Q13 & Hfr3).
      destruct (dstoreA R3 m1 m X 1 HF HK3 HD3 Q13 ltac:(lia) Hbufp) as (R4 & m4 & Hms4 & HF4 & C4 & AG4 & G4 & HK4 & Hfr4).
      exists R4, m4. split.
      { eapply mstepsF_trans; [exact Hms0|]. eapply mstepsF_trans; [exact Hms1|].
        eapply mstepsF_trans; [exact Hms2|]. eapply mstepsF_trans; [exact Hms3 | exact Hms4]. }
      split; [exact HF4|]. split; [exact C4|]. split; [exact AG4|]. split; [exact G4|]. split; [exact HK4|].
      intros r Hr. frw Hfr4 Hr. frw Hfr3 Hr. frw Hfr2 Hr. frw Hfr1 Hr. apply Hfr0. frs Hr.
    + destruct (HS2 eq_refl) as (P14 & P11 & P15).
      destruct (dloopA 224%nat 0 R2 m1 m X ltac:(lia) ltac:(lia) ltac:(lia) HF HK2 HD2 Hbufp Hty P14 P11 P15)
        as (R3 & Hms3 & HK3 & HD3 & Z3 & Hfr3).
      replace (32 + 0) with 32 in Hms3, Z3 by lia.
      destruct (TFB6u_3.anynz X 32 224) eqn:EA.
      * destruct (li1A R3 m1 m X HF HK3 HD3 Hbufp) as (R4 & Hms4 & HK4 & HD4 & Q13 & Hfr4).
        destruct (dstoreA R4 m1 m X 1 HF HK4 HD4 Q13 ltac:(lia) Hbufp) as (R5 & m5 & Hms5 & HF5 & C5 & AG5 & G5 & HK5 & Hfr5).
        exists R5, m5. split.
        { eapply mstepsF_trans; [exact Hms0|]. eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|].
          eapply mstepsF_trans; [exact Hms3|]. eapply mstepsF_trans; [exact Hms4 | exact Hms5]. }
        split; [exact HF5|]. split; [exact C5|]. split; [exact AG5|]. split; [exact G5|]. split; [exact HK5|].
        intros r Hr. frw Hfr5 Hr. frw Hfr4 Hr. frw Hfr3 Hr. frw Hfr2 Hr. frw Hfr1 Hr. apply Hfr0. frs Hr.
      * destruct (dstoreA R3 m1 m X 0 HF HK3 HD3 (Z3 eq_refl) ltac:(lia) Hbufp)
          as (R4 & m4 & Hms4 & HF4 & C4 & AG4 & G4 & HK4 & Hfr4).
        exists R4, m4. split.
        { eapply mstepsF_trans; [exact Hms0|]. eapply mstepsF_trans; [exact Hms1|].
          eapply mstepsF_trans; [exact Hms2|]. eapply mstepsF_trans; [exact Hms3 | exact Hms4]. }
        split; [exact HF4|]. split; [exact C4|]. split; [exact AG4|]. split; [exact G4|]. split; [exact HK4|].
        intros r Hr. frw Hfr4 Hr. frw Hfr3 Hr. frw Hfr2 Hr. frw Hfr1 Hr. apply Hfr0. frs Hr.
Qed.

End Walk.
End FXG.
