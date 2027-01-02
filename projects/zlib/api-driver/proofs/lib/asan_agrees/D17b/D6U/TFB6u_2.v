                                                  
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod BitsLib BuildTreeLib TrSmallModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel ScanModel SendModel TreesTab CompressModel
  BuildTreeModel GenBitlenModel RefSendTree3 RefSendTree4 RefFlushBlk9 RefFlushBlk11.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import Segs6u DS6u TreesRod6u Callee6u TreesApi6u TrApi6u FillWin6uD
  CompressBlk6u_1 CompressBlk6u_4 BuildTree6u_11 TrSmall6u TrStored6u ScanTree6u SendTree6u_1 SendTree6u_5 TFB6u_1.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_TFB6u_2 () := KReplay.lz_vm "#$^5C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2le!u]>Z01C:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState8ds_level!ta>t!sB<3pow!t~@2!u{82eq00C8!u@UPropExec4getrK!wID!x^-!tL-4True01C!se@4BvWfC9!tqT2E1:SymEx2Expr2zw!sjY7BitsLib2BR!x`V4D17b3D6U6Segs6u8s6u_segs!t[a3BRH!xy=add!t,Y8DSLayout8dsl_SIZE!snb=p_pending_buf!z@9or00!t5Y6MemRel;sub_franges!{K:x!~b49Datatypes6option00I!{mU6CatSim6msteps!|Xbmkst!yyf7s6u_rom!ug<4bool!#5P=3ltb!tV_7TFB6u_12FIC<!smd23FXG4Walk5FRAMEI!#5;>!xT=3nat!y~b4cel!#7C<6of_na!#7G=su!vtiKR!u<Y9!#5c$Tac6reg_inK!y7<list!#<l-!sF81K!ywA2!#59`6BR_out!#4/a;dsl_scalars!sqb:dsl_arrays!#>9e9TreeM!s0$tree_len!toc9dsl_pendA!{M`9!s7$!wB]!sm&6mappedC!#BY7notK!#76B2!v,glevelK!~s@2!sEA1!}k_:TreesApi6u:call_frame!~ear!su$;TFB_FRAME6u!#9l^9u64_range!#Bd@;bv_unsigned!u6g6ubt_S8!#6M<modulo!t9m1!sqg7ubt_pb!srh8ubt_win1!#C2bp_window!tcg9ubt_strm!tdc6p!sm$!tbp8!#3S78eq_ind_rC3!{#%7tactics<f_equal_helpK!#Ll:1!zA<>pow_pos_nonnegI!#L0<!#B&<:pow!sf+!sJ&9micromega:ZM!s1';!s_%!vA$!#@U=!#<i$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr02!stD3Op2!spG3!sIE4!sIE!#Ay=!v<$1!v{<8B!um&C!yl@CZ!sT$Checker_sound!#C=A1!sxA=!sx0C!z$<4findI!#Xqq=d!s3%_state!#IEZ!#E8&;BR_st_other!#^<:?!s<26BvBase=Z_to_le_bytesK!vP@!~80!z@E5Psatz06!sOK2!tLN1!#3>?3!sD@1!#3>E8!|nI3!sMI5!t@F6!sJF!snG!~-F7C!#F0;length!#BeU7CatExecD!sh%_!ym0!{Da@!#Xd,_mono!tm^6w!{N&!#<27x!#`l93and!#GefRod6uAtrees_rod_clear6u!#SSf3GFB!#@wY!ti'B!tg2_wr!uij3R6u!xrZRomRead<wr_ok_w!ye_!sq&:!sq%refl!#Bd76!#Bd$!#8_5;ZifyClasses7rew_iff!sMB9and_morph!#Cx8iff!tX&!sm@5mkre!sKC6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t`Eapp!sK69SatDivModCZ_mod!#Db%!s,&!#T7_>!s7$_out!vR%!~eVStoreOk<!y_%_grows!tb`@cell_write!#<n%!|A^<SendTree6u_1B!t$-same_!#_y=8ltb_spec!#E{;8BoolSpec00!#59+5Lists7ListDef6Forall02I!v/Y!#_|$8sidecond!#c&[!sn'c_deno!#ZZY!#aZ+3mkE!#;7;3app!t/c6NoVals!#7lgtfF!ufdF0'K!x0i1K!#|9?5Instr;branch_!sX$2!tHY!#u5,4expr0;!snj!t^k!v$U1!wJj3!sn`6region!t\l5!u~T4!wHj<C!snc2ed!#GfE7!#Xl75Fals!#Xm>7add_0_r!#9C_<cell_read!#8;>3mu!#qs<9mod_small!#dz^3rdn!#iMC1!#PyR!#<b$le_to_Z!x=d6szwrap!snd<!sn%!vS%!#MSD6!w^=opp!#<JB1!#;Z_9scs!#;[h=!t^%_of_rev!}Yj3!tdc7pins_ok!#_Q<prod00I!t~i0K!t6A1C!x<:3nt!#IF,7!#G9%?Relation!s6&;reflexivity!sTEBPreOrder_R!s]&e!z$<;le_preorder!vJ<:comparison!u`>!sL/2!#6advv!xrc8vb_go!#B-X!#_Y2;LmatchModel8pb!#r|%!#`Yq?ds_dyn_ltree_fc!t-~ee_dl!t-{d!t-z=ds_bl_!v<z!t+/!u2h!#X]$Tab>bl_!|p$_bound!|&d3vf1!|'df!|''!#6hbrg!so$!#OQ_!#E3&!#OO`7flat_ok!#Nb<s!wD[!tv'sok!t/@fst!#@ZJ>Riscv!sE+8store_ok!wWc>symex_!su+!#Yt@;!#\l%_rev!#F-2Peano2l!#F'54Znat5Nat2Z6inj_l!#9X<6to_na!#?Mc8!y}&!znd;!v=&!}@$!$<9n2pC!#M1_9sym!#q{%1!|[asentry00K!slg!tZa!uK-!~:a3run!xid!uH$!t]%!$A%=N00!$1n@5bv_eq!#4Y`regs!~K\!wi+_r!$Le[!#7h,changed!sndsr_pi!$<aZ!uJ&5sr_i!#7Kainv!vyc4s_pc!sh`9mem!#Mx^!v-+_log!$1[;tra!w7b6sr_ge!#7Fc:!$F~$_sub".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.   (*           step 3,                text-local; every Section proof pinned by Proof using *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 (               ),               *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
End FXG.
Local Opaque length_code_a dist_code_a extra_lbits_a base_length_a extra_dbits_a base_dist_a
             static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl bl_order_a extra_blbits_a.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp : Z).
Variables (buf : option Z) (bufp len last : Z).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation SP := (sp - 64).
Local Abbreviation BRm := (BR6u F mem0 S p PBL).

Hypothesis HH : FBHu F mem0 mem S p PBL ds ra sp buf bufp len last.

Let MEMSET : memset_run6u := fbh_mset _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let MEMCPY : memcpy_run6u := fbh_mcpy _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HLb : BRH F S p PBL := fbh_L _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HFS : sub_franges F S dsl_SIZE := fbh_FS _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hret : ret_ok ra := fbh_ret _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HBR0 : BRm mem ds := fbh_br _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hbinv : BINV PBL ds := fbh_binv _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRC0 : trees_rod_clear6u mem := fbh_rod _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hlast : 0 <= last <= 1 := fbh_last _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hlen : 0 <= len < 2 ^ 32 := fbh_len _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hcf : call_frame F mem S PB PBL sp TFB_FRAME6u := fbh_fr _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HPBL : 0 < PBL := fbh_pbl _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HUB : UBT S p := fbh_ub _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hsp : TFB_FRAME6u <= sp <= 2 ^ 63 := proj1 Hcf.
(* [comment removed for export] *)
Local Abbreviation GFB := (TFB6u_1.GFB S p PBL sp).
Local Abbreviation FI := (TFB6u_1.FI F mem0 mem S p PBL sp).
Local Abbreviation KR := (TFB6u_1.KR S sp last).
Local Abbreviation VB := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U.TFB6u_1.VB.
Local Abbreviation FBv := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U.TFB6u_1.FBv.
Local Abbreviation KPN := TFB6u_1.KPN.
Local Abbreviation KRW := (TFB6u_1.KRW S sp last).
Local Abbreviation KPW := TFB6u_1.KPW.
Local Abbreviation KR_W := (TFB6u_1.KR_W S sp last).
Local Abbreviation HS8 := (TFB6u_1.HS8 F mem0 mem S p PBL ds ra sp buf bufp len last HH).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac nf := cbn [TFB6u_1.tfF].

(* [comment removed for export] *)
Local Ltac fb_read :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      lazymatch v with
      | pb ?tt ?i =>
          match goal with H : cells sg m ?P 4 2%nat ?len (arr_get tt) |- _ =>
            eapply (pb_read4m sg m P len tt i a H); [lia | lia] end
      | arr_get bl_order_a ?i =>
          match goal with H : cells sg m ?P 1 1%nat _ (arr_get bl_order_a) |- _ =>
            eapply (bytes_read_at sg m P _ (arr_get bl_order_a) i a _ H); [lia | pose proof (bl_order_bound i); lia | lia | reflexivity] end
      end
  end.

Local Ltac side_closer :=
  try solve [ assumption
            | rewrite zw_u; reflexivity
            | nf; first [ assumption | lia
                        | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia); lia ]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; nf; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | nf; fb_read
            | change (2 ^ 3) with 8 in *; change (2 ^ 1) with 2 in *; zcond_close
            | nf; change (2 ^ 2) with 4 in *; zcond_close
            | nf; match goal with H : zaluw ALU_SRL _ _ = 0 |- _ => rewrite !H end; zcond_close
            | nf; apply SendTree6u_1.srl_check0u; lia
            | nf; symex_read_auto
            | nf; symex_store_auto
            | nf; symex_sok_auto
            | intros; nf; first [apply pb_range | apply bl_order_bound] ].

(* [comment removed for export] *)
(*      (             , the open-assert method of          's Ifw1          /            , copied text-local): symex_open =
   E1/SymEx2Tac.symex word for word, except that its five side-condition asserts (scs, pins, vb, fb, sok) are left OPEN as goals
   1-5; the main branch (symex_sound, R HR Hfr Hms) is finished in the same sentence. ob_sc .. ob_sok are the tactics symex runs
   in those branches, word for word, each followed by this text's run-wrapper tail on its leftovers. A run sentence over a *_open
   wrapper is followed by `5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.` (last goal first). The engine is unchanged. *)
Local Ltac symex_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hinv := fresh "Hinv" in
      assert (Hsc : scs_denot segs mem EE scsr);
      [ idtac
      | let Hsc0 := fresh "Hsc0" in
        assert (Hsc0 : scs_denot segs mem EE scs)
          by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc);
        clear Hsc; rename Hsc0 into Hsc;
        assert (Hpins : pins_ok EE regs pins);
        [ idtac
        | assert (Hvb : vb_goals EE vbx);
          [ idtac
          | let fbv := eval vm_compute in (c_fb C) in
            assert (Hfb : fb_goals EE fbv);
            [ idtac
            | assert (Hsok : rg_goals segs mem EE sok);
              [ idtac
              | destruct (symex_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                          ss1 scs
                          ltac:(vm_compute; reflexivity)
                          ltac:(reflexivity)
                          ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                          Hsc Hpins Hvb Hfb Hsok)
                as (R & HR & Hfr & Hinv & Hms);
              clear Hsc Hpins Hvb Hfb Hsok;
              let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
              change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
              cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
              symex_cbn_in Hms; symex_pc_lit_in Hms
            ] ] ] ] ]
    end
  end.
Local Ltac ob_tail := match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac ob_sc :=
  (unfold scs_denot;
   repeat first [ apply Forall_nil | apply Forall_cons ];
   symex_cbn; symex_auto); ob_tail.
Local Ltac ob_pins :=
  (cbn [pins_ok];
   repeat match goal with
          | |- context [reg_of_nat (Z.to_nat ?z)] =>
              let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
              change (reg_of_nat (Z.to_nat z)) with n
          end;
   symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto); ob_tail.
Local Ltac ob_vb :=
  (cbn [vb_goals]; symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto); ob_tail.
(* ob_fbq: this text's context-free closer of the frame-value bound goals (the last alternative of its side_closer, which
   closes them in the original after every lia has failed over the whole context), tried first (           's ob_fbq) *)
Local Ltac ob_fbq := intros; nf; first [apply pb_range | apply bl_order_bound].
Local Ltac ob_fb :=
  (cbn [fb_goals]; symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I;
   try solve [ob_fbq];
   try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto); ob_tail.
Local Ltac ob_sok :=
  (cbn [rg_goals];
   repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
   unfold rg_goal; cbn [fst snd]; symex_cbn;
   repeat match goal with
          | |- context [Z.to_nat ?e] =>
              let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
          end;
   try (split; [lia|]); try (split; [lia|]); symex_auto); ob_tail.
Local Ltac run C fuel dirs rds pins pv X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U.TFB6u_2.FXG.Walk.VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs C fuel dirs rdv pinsv vbv NoRegions pv NoVals (TFB6u_1.tfF X) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run_open C fuel dirs rds pins pv X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U.TFB6u_2.FXG.Walk.VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs C fuel dirs rdv pinsv vbv NoRegions pv NoVals (TFB6u_1.tfF X) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.
(* [comment removed for export] *)
Local Ltac runv C fuel dirs rds pins pv rv X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U.TFB6u_2.FXG.Walk.VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs C fuel dirs rdv pinsv vbv NoRegions pv rv (TFB6u_1.tfF X) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac runv_open C fuel dirs rds pins pv rv X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U.TFB6u_2.FXG.Walk.VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs C fuel dirs rdv pinsv vbv NoRegions pv rv (TFB6u_1.tfF X) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.
Local Ltac run_dbg C fuel dirs rds pins pv :=
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U.TFB6u_2.FXG.Walk.VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_dbg s6u_segs C fuel dirs rdv pinsv vbv NoRegions pv (mkst regs pc m s6u_rom)
  end.

(* [comment removed for export] *)
Local Ltac open_br6 HB :=
  let HS' := fresh "HS'" in let HPB' := fresh "HPB'" in let HD := fresh "HD" in
  pose proof HLb as HL'; destruct HL' as (HS' & HPB' & HD & _); unfold dsl_SIZE in HS', HD;
  let MS := fresh "MS" in let MP := fresh "MP" in let Hsc := fresh "Hsc" in let Har := fresh "Har" in
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & _ & _ & MS & MP & _); unfold mapped, dsl_SIZE in MS, MP;
  let C40 := fresh "C40" in let C16 := fresh "C16" in let C5936 := fresh "C5936" in let C5940 := fresh "C5940" in
  let Cpb := fresh "Cpb" in
  destruct (BR_cells _ _ _ _ _ _ _ _ _ _ _ HB) as (C40 & C16 & C5936 & C5940 & Cpb); dsred in C40; dsred in C5940; dsred in C5936; dsred in Cpb;
  let TLc := fresh "TLc" in let TLd := fresh "TLd" in let TDd := fresh "TDd" in let BLc := fresh "BLc" in let BLd := fresh "BLd" in
  pose proof (arrays_fc s6u_segs _ _ _ TL Har) as TLc; pose proof (arrays_dl s6u_segs _ _ _ TL Har) as TLd;
  pose proof (arrays_dl s6u_segs _ _ _ TD Har) as TDd;
  pose proof (arrays_fc s6u_segs _ _ _ TB Har) as BLc; pose proof (arrays_dl s6u_segs _ _ _ TB Har) as BLd;
  rewrite ?SendTree6u_1.tree_dl_set_bi_buf in TLd; rewrite ?SendTree6u_1.tree_dl_set_bi_buf in TDd;
  rewrite ?SendTree6u_1.tree_fc_set_bi_buf in TLc; rewrite ?SendTree6u_1.tree_fc_set_bi_buf in BLc; rewrite ?SendTree6u_1.tree_dl_set_bi_buf in BLd;
  cbn [toff tsize tree_fc tree_dl] in TLc, TLd, TDd, BLc, BLd;
  replace (S + 212 + 2) with (S + 214) in TLd by lia; replace (S + 2504 + 2) with (S + 2506) in TDd by lia;
  replace (S + 2748 + 2) with (S + 2750) in BLd by lia;
  let Hsp' := fresh "Hsp'" in pose proof Hsp as Hsp'; unfold TFB_FRAME6u in Hsp';
  let HPBL' := fresh "HPBL'" in pose proof HPBL as HPBL';
  let Hcf' := fresh "Hcf'" in let HfS := fresh "HfS" in let HfP := fresh "HfP" in
  pose proof Hcf as Hcf'; destruct Hcf' as (_ & _ & _ & HfS & HfP); unfold TFB_FRAME6u, dsl_SIZE in HfS, HfP.

(* [comment removed for export] *)
Local Ltac open_fi HF :=
  let HB := fresh "HB" in let HRC := fresh "HRC" in let HAG := fresh "HAG" in let MF := fresh "MF" in let HGR := fresh "HGR" in
  pose proof HF as HF'; destruct HF' as (HB & HRC & HAG & MF & HGR); unfold mapped in MF; open_br6 HB.

(* [comment removed for export] *)
Local Ltac wr_tower MS MP :=
  repeat (apply wr_ok_wbytes;
          [ | let x := fresh "x" in let Hx := fresh "Hx" in
              intros x Hx; rewrite ?length_Z_to_le_bytes in Hx; cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx;
              first [ apply MS; lia | apply MP; lia ]
            | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ]);
  apply wr_ok_refl.

(* [comment removed for export] *)
Local Ltac ag_tower HAG :=
  repeat (apply agree_out_wbytes;
          [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
            | rewrite ?length_Z_to_le_bytes; unfold TFB6u_1.GFB;
              first [ apply sub_franges_here; unfold dsl_SIZE; cbn; lia | apply sub_franges_later; apply sub_franges_here; cbn; lia ] ]);
  exact HAG.

(* [comment removed for export] *)
Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A; nf;
            first [reflexivity | assumption | f_equal; lia | f_equal; f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); lia
                  | rewrite zw_u; assumption
                  | lazymatch goal with |- zw ?a = zw ?b =>
                      lazymatch isZcst a with true => lazymatch isZcst b with true =>
                        apply bv_eq; vm_compute; reflexivity end end end ] end
        | idtac ].
Local Ltac regs_of HR Hfr := repeat split; reg1 HR Hfr.
(* [comment removed for export] *)
Local Ltac cnt_reg HR :=
  lazymatch goal with |- getr ?R ?r = _ =>
    let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
    rewrite ?lxor_ltb1 by lia; rewrite ?Z.eqb_refl;
    try (replace (_ =? _) with false by (symmetry; apply Z.eqb_neq; lia));
    vm_compute; reflexivity
  end.
Local Ltac kregs HR Hfr := unfold TFB6u_1.KR; regs_of HR Hfr.
Local Ltac kd H := destruct H as (K8 & K9 & K20 & K21 & K2).
Local Ltac kdw H := destruct H as (K8 & K9 & K2).
Local Ltac kregsw HR Hfr := unfold TFB6u_1.KRW; regs_of HR Hfr.

(* [comment removed for export] *)
Local Ltac vcongr := first [ reflexivity | apply pb_mod16 | apply szwrap32_mod16 | rewrite szwrap32_mod16; reflexivity
                           | rewrite Z.mod_mod by lia; reflexivity
                           | rewrite szwrap32_mod16, wrap32_mod, mod_pow2_mod_pow2 by lia; reflexivity
                           | apply mod16_congr; lia
                           | apply mod16_up; lia
                           | rewrite land16_mod; first [apply mod16_congr; lia | apply mod16_up; lia]
                           | rewrite ?szwrap32_mod16, ?Z.mod_mod by lia; first [apply mod16_congr; lia | apply mod16_up; lia]
                           | repeat (rewrite (szwrap_small 16) by lia); first [reflexivity | apply mod16_congr; lia] ].
Local Ltac vwrap := first [ reflexivity | apply pb_wrap16 | symmetry; apply wrap16_id; lia
                          | rewrite wrap16_mod'; first [reflexivity | apply mod16_congr; lia | apply mod16_up; lia]
                          | rewrite wrap16_mod', szwrap32_mod16; reflexivity
                          | rewrite wrap16_mod', wrap32_mod, mod_pow2_mod_pow2 by lia; reflexivity
                          | apply wrap16_id'; lia
                          | apply land16_wrap16; first [apply mod16_congr; lia | apply mod16_up; lia] ].
Local Ltac vrange := first [ apply pb_range | lia | apply Z.mod_pos_bound; lia | apply land16_range ].
Local Ltac rbm := first [ assumption | apply szwrap16_mod; assumption | apply szwrap16_mod; lia
                        | lazymatch goal with H : SendTree6u_1.RBr _ _ _ |- _ => exact H end
                        | apply Z.mod_small; lia ].

Local Ltac st_flush vnorm :=
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); st_eq;
  [ vnorm; f_equal;
    [ f_equal; [lia | apply byte0_eq; unfold sb_nb; first [eapply nb_eqm2 | eapply nb_eqm2']; [lia | rbm | vnorm; vcongr]]
    | lia
    | apply byte1_eq2; unfold sb_nb; first [eapply nb_eqm2 | eapply nb_eqm2']; [lia | rbm | vnorm; vcongr] ]
  | lia
  | first [reflexivity | vnorm; apply SendTree6u_1.srl_eq'u; [vrange | vwrap | lia]]
  | first [reflexivity | vnorm; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; lia] ].
Local Ltac rb_flush r HR vnorm :=
  unfold SendTree6u_1.RBr; let A := fresh "A" in symex_reg HR r as A; rewrite A, u_zw, mod_pow2_mod_pow2 by lia;
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); rewrite upd4_bi_buf;
  vnorm; apply SendTree6u_1.srl_eq'u; [vrange | vwrap | lia].
Local Ltac bv_flush r HR vnorm :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid;
  vnorm; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; lia.
Local Ltac st_keep vnorm :=
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); st_eq;
  [ reflexivity
  | reflexivity
  | first [reflexivity | vnorm; unfold sb_nb; first [eapply nb_eqm2 | eapply nb_eqm2']; [lia | rbm | vnorm; vcongr]]
  | first [reflexivity | vnorm; repeat (rewrite (szwrap_small 32) by lia); lia] ].
Local Ltac rb_keep r HR vnorm :=
  unfold SendTree6u_1.RBr; let A := fresh "A" in symex_reg HR r as A; rewrite A, u_zw, mod_pow2_mod_pow2 by lia;
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); rewrite upd4_bi_buf;
  vnorm; unfold sb_nb; first [eapply nb_eqm2 | eapply nb_eqm2']; [lia | rbm | vnorm; vcongr].
Local Ltac bv_keep r HR vnorm :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid;
  vnorm; repeat (rewrite (szwrap_small 32) by lia); lia.
Local Ltac sll_flush r HR vnorm :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid;
  vnorm; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; f_equal; lia.
Local Ltac sll_keep r HR vnorm :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid;
  vnorm; repeat (rewrite (szwrap_small 32) by lia); f_equal; lia.

(* [comment removed for export] *)
Local Ltac site_fin Hms HR Hfr HB HRC HAG MF HGR MS MP tst tregs :=
  lazymatch type of Hms with
  | msteps _ _ (mkst ?R _ ?M _) =>
      br_fwd HB M;
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ split; [eapply BR_eqst; [exact HB2|]; clear HB2; tst
                        | split; [ apply (trees_rod_clear_wr R6u _ _ HRC); wr_tower MS MP
                                 | split; [ ag_tower HAG
                                          | split; [ intros x Hx; repeat apply wbytes_grows; apply MF; exact Hx
                                                   | intros x Hx; repeat apply wbytes_grows; apply HGR; exact Hx ] ] ] ]
                 | tregs ]
      end
  end.
(* [comment removed for export] *)
Local Ltac site_finx Hms HR Hfr HB HRC HAG MF HGR MS MP tst tregs :=
  lazymatch type of Hms with
  | msteps _ _ (mkst ?R _ ?M _) =>
      br_fwd HB M;
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ split; [eexists; eapply BR_eqst; [exact HB2|]; clear HB2; tst
                        | split; [ apply (trees_rod_clear_wr R6u _ _ HRC); wr_tower MS MP
                                 | split; [ ag_tower HAG
                                          | split; [ intros x Hx; repeat apply wbytes_grows; apply MF; exact Hx
                                                   | intros x Hx; repeat apply wbytes_grows; apply HGR; exact Hx ] ] ] ]
                 | tregs ]
      end
  end.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition FRAME (m : word -> option byte) (regs0 : bvmap 5 word) : Prop :=
  cell s6u_segs m (SP + 56) 8 (bv_unsigned ra)
  /\ cell s6u_segs m (SP + 48) 8 (bv_unsigned (getr regs0 8)) /\ cell s6u_segs m (SP + 40) 8 (bv_unsigned (getr regs0 9))
  /\ cell s6u_segs m (SP + 32) 8 (bv_unsigned (getr regs0 18)) /\ cell s6u_segs m (SP + 24) 8 (bv_unsigned (getr regs0 19))
  /\ cell s6u_segs m (SP + 16) 8 (bv_unsigned (getr regs0 20)) /\ cell s6u_segs m (SP + 8) 8 (bv_unsigned (getr regs0 21))
  /\ cell s6u_segs m SP 8 (bv_unsigned (getr regs0 22)).

Lemma FRAME_keep : forall m m' regs0,
  (forall a w v, cell s6u_segs m a w v -> SP <= a -> a + Z.of_nat w <= sp -> cell s6u_segs m' a w v) ->
  FRAME m regs0 -> FRAME m' regs0.
Proof using .
  intros m m' regs0 HC (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8). unfold FRAME.
  repeat split; (apply HC; [assumption | lia | cbn; lia]).
Qed.

(* [comment removed for export] *)
Lemma FRAME_fi : forall m1 m X regs0, FI m1 m X -> FRAME m1 regs0 -> FRAME m regs0.
Proof using HLb Hcf.
  intros m1 m X regs0 (_ & _ & HAG & _ & _) HF.
  pose proof Hcf as (Hsp0 & _ & _ & HfS & HfP). unfold TFB_FRAME6u, dsl_SIZE in *.
  pose proof HLb as ((HS1 & HS2) & (HP1 & HP2) & _).
  apply (FRAME_keep m1 m regs0); [|exact HF].
  intros a w v Hc Ha1 Ha2. apply (cell_agree_out s6u_segs GFB m1 m a w v HAG); [| lia | lia | exact Hc].
  unfold TFB6u_1.GFB. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin; unfold dsl_SIZE in Hin; lia.
Qed.

Definition pC : cfg := CFG OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U.TFB6u_2.FXG.Walk.FBv [] [EVar 50%nat] [(addr! (AddrU.f__tr_flush_block + 0x58)); (addr! (AddrU.f__tr_flush_block + 0xc0)); (addr! (AddrU.f__tr_flush_block + 0xa1c)); AddrU.f_bi_windup] [].

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma pro_blk : forall regs,
  0 <= ds_level ds < 2 ^ 31 ->
  getr regs 10 = zw S -> getr regs 11 = zw bufp -> getr regs 12 = zw len -> getr regs 13 = zw last ->
  getr regs 2 = zw sp -> getr regs 1 = ra -> 0 <= bufp < 2 ^ 64 ->
  exists R m1,
    msteps s6u_segs (mkst regs ((waddr! AddrU.f__tr_flush_block) : word) mem s6u_rom)
           (mkst R (if 0 <? ds_level ds then ((waddr! (AddrU.f__tr_flush_block + 0x58)) : word) else ((waddr! (AddrU.f__tr_flush_block + 0xc0)) : word)) m1 s6u_rom)
    /\ FI m1 m1 ds /\ FRAME m1 regs
    /\ (forall a w v, cell s6u_segs mem a w v -> 0 <= a -> (a + Z.of_nat w <= SP \/ (sp <= a /\ a + Z.of_nat w <= 2 ^ 64)) -> cell s6u_segs m1 a w v)
    /\ KR R /\ getr R 18 = zw len /\ getr R 19 = zw bufp
    /\ (forall r : reg, reg_in r [2; 8; 9; 10; 11; 18; 19; 20; 21]%bv = false -> getr R r = getr regs r).
Proof using HBR0 HLb HPBL HRC0 HUB Hlast Hlen Hsp.
  ltac2:(KReplay.run1z (kr_t_TFB6u_2 ()) [] "#34Ip%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>g003LS1?g003gS1@g004CS1Ag004aS1Bp,2dsO1O2S1Cg006:S1DQ!s=+g006VS1Eg0073S1F!tL/GQ1FQ11!s%-!s?&H!s,%IO1S1JO2S1KO2S1LO2g007QS1MQ1=g007kS1Nf1g008lS1OQ15Q!t/&!uz$PO1S1Qg009OS1Rg009kS1S!sL$QO2dO3S1T!sy$:NS1Up,1SO1O3Q!t+$Q1Nf2Q!sz,1!sz&VO1S1WQ1RQ!sp&W!sp&XO2Q1Up,4bufp!sn13Q!tj02!u`/YO1S1ZO1S1[!s{-[!s{$!sx&3len!sw14!tg1!sj$\O1S1]!sj-]!sj/4last!sk15!sk'G!s[-G!uD&^!s^&2s!uB26!tI-3O1!sa-!s7%!sf&_O2p,2raO3Q1?Q1@Q1A!v9'2S1`Q1D!s5&Q1EQ!xv&!z6$aO2S1bO2S1cO2p,4HBR0g00;RS1dg00<SS1e!vg-!vm+!{H5!s;+\O1!s$/S1fO1S1g!s<3h!s}71Q!sO5i!tN:1Q1f!sR1O1S1jp,1Fp,4mem0p,1Sp,1pp,3PBLp,3mem!|5%;p,4HPBLQ1D!vI$3PBLO2p,3HLbg00=_!sl%!se/O4!vy$!v|+1SO2S1kQ!}W$>aS1lp,1Sg00?>S1mO2S1n!w3-1Q!|l%oO1S1!w[$qO2O2S1r!s|/g00@FS1sp,1p!~@%t!s?$lQ!s:'!ty'S1uQ1qO2S1vO2S1wQ1?g00ASS1x!sX$n!sX+O2!s7$u!u$%O2S1y!sS&mS1zp,1FQ!u1%!w,-!~$${O1S1|O1S1}O2!sC$8O1S1~!yz&!sa:!x9/!s2+V!wb$20O1S2!wp'22!w}+2Q1G!s|A1Q!sU1FQ17!|7%!sW&!v=13O2!ua$23O2S24O2S25g00C6S26Q1>Q1>Q26!#5&$CPS27Q!#7^%8!th%8O1S29pB1000S2:Q2:!vP%D2S2;Q1eg00E5S2<p,2fxf>!}Y$<!#3u01!zm4!s2+|!uw'=!s,%>O!{'32?Q1RO3S2@!zr%g00F6S2AO5Q!tC'1g00GAS2B!u<%GaQ1AQ!#8j-2C!te7!tn-!tF7D!tF&E!uI@!}5'!u7%!sl5F!sl&Gn010!s#$20000f0Q2AO5S2H!xZ$g00H>S2I!}f0!}X%!}l12spf0f0!uQ%:S2J!sc%IES2Kf0f>O2!s7%JXS2Lg00K6S2MQ!s1%US2NQ1e!t#%f2f1f0O5S2O!|}%f!y5$PQ!|B&lf4g00LWS2Qf3!vc%Rg00M7S2S!tU$Q1aO2S2T!t@$Q1@!tj%4!|p%2RQ1b!z6'UQ!tF$f6f5f4f3O5!yc%!s+/i201vpB1120i211w!s1$1i221a!s1$2S2V!uO%MTS2W!v4%2sp!#9S%f1O4S2X!tW$!#8{&1!#;?01!|3$S2YO1S2ZO1S2[!w`&\!#;11S2]!so<1Q2Y!xF%^!sd&_!#<i2S2`!|P$5O1S2aQ1MQ2Bg00N[S2bf0g00ObS2cQ2a!#;I-O3S2dQ!s=0~!s=&e!s=1F!tP$S2f!sE&g!sE1Q!s=&h!s=1W!s=&i!s=&2\!s/'_!t,31{O1S2j!sW&k!sE41!#5h$2lO1S2m!sM&ng00PBS2oQ2aO1S2pO3!s$3S2qO2g00PbS2rO3S2s!#@3,f!yw$tQ1Nf@f1O2O3!y-'31r!xp$!#4t%!s$'i242m1pB0124O2i251R!s3$5O2f0Q1rQ25!x3$wQ24Q!#5>-!#4p&Q2;Q1e!#3I'BQ!#3f&!}N$Q!}N&Q!|o$Q!|j$B!{P%!zG$Q!z'%!y@%2`!vh$!uF'!u=%D!u=/!u87!u2'!u,/!t|$1?Q1yQ23!u,GF!u,EF!u,PH!u,WyQ23g00QBQ1eQ1hQ1iQ!#?aHf>O<!~5%RG!sb1!#5R02dsO8S2u!sR%SR!#4t'!~g&dsO4S2v!sE%T\S2w!#8J%!s8%V3!sW/p!sW+x!sE%W<S2y!#6x3O3S2z!sG%XCS2{!t?,Q1!sC$|!vc$!s>&!#<c3S2}!#:+$YGS2~!~e$9!t-&f0O1g00Y`S30Q28O1S31O3O1Q!sN,3memf1O1Q!s@%!{s'61x!wZ$6S32O2S33O2S34O2S35O2S36O2S37O2S38!xc&uQ38!y^GK!y^EK!y^PM!y^V!t|%1?Q2vQ37!u,GO!u,EO!u,PQ!u,W!t|$1?Q!z4,36!u4GS!u4ES!u4PU!u4W!u'/1?Q2xQ35!u4GW!u4EW!u4PY!u4W!t|$1?Q2zQ3!#87G[!u,E[!u,P]!u,W!t|$1?Q2|Q3!#87G_!u,E_!u,Pa!u,W!t|$1?Q2}Q32!u,Gc!u,Ec!u,Pe!u,W}Q32g00ZB!#9ZAfIO9Q!#GJ,!#N9612Q1ZO1S39!#IZ'3:O2S3;g00[KS3<Q!s%'g00[jS3!#LH$3>O1S3?O1S3@!#Kb,5p,3Hcfg00\!#Is%!#9\+!#9H/p,2spg00][S3AO7Q!#S/'3A!#Xx$2S3B!#HU&!#Rl$3CO2S3DQ!#PY+!#I1&3AO2S3EQ3AO3S3F!w4$!#:g&!s=+G!s_$!#SH&3EO2!t,'!#SD'3H!sG'u!sG0!#Sv,O2S3IO2S3JO2S3KO2S3L!yPGi!yPEi!yPPk!yPV3DQ3LQ1?Q3FQ3K!u,Gm!u,Em!u,Po!u,W!t|$1?Q3GQ3J!u,Gq!u,Eq!u,Ps!u,W!t|$1?Q3HQ3I!u,Gu!u,Eu!u,Pw!u,WHQ3If5!|P,!#S#'!#[N02l!#Un,3MO2S3NQ3MO3g00^kS3O!#c;$1Q!#^?,`1S3PQ1<!sA%2S3QO2Q1DQ3Q!#Sf%Q3OQ1Nfx!#PD-!#dC&~!#d>$3RO2S3S!t#-Q!sz$Q3SO2S3T!sx&T!sx1y!sx&2f!sx,2f!sx&UO2S3V!sx6VO2S3W!sx&W!sx1z!sx'!#h;,2!#h;$S3XO2S3Y!sx6YO2S3Z!sx&Z!sx1{!sx'^!sx-^!sx&[O2S3\!sx6\O2S3]!sx&]!sx1|!sx'j!sx-j!sx&^O2S3_!sx6_O2S3`!sx&`!sx1}!sx'm!sx-m!sx&!xA$b!sx6bO2S3c!sx&c!sx1~!#X#0!#b,$3d!t,,3d!t,&eO2S3f!t,6fO2S3g!t,&g!t,&g00`[!#Ni,HUBO3Q1!#\+%afS3h!#:6$~O2S3iQ1A!zy$bF!sZ5D!#g;'g00cQ!sG9!#8s,g00d]!sL9g00ej!sN-g2!sN<h@S3!sQ/iF!uD9Q3hQ!sO'!uD&k!uD'jTS3lQ1=!#n?+!s3$MQ1=f0Q1UQ1lQ2T!#^:$3mO1S3nO3i271b!~p$7g00k2Q2L!si%!sl'Q3mg00kOS3o!sB%!#3g$Q1U!tw$kiS3pQ1GQ1pO2S3q!v>'GO2S3r!x%&1p!wv%1AQ1qO2!#4Q'000S3s!sK'!sY$tg00lQS3ug00lmS3v!t&%f1O3pB0000i282Ha!u$$8S3wQ3tQ3u!si'!t'/!sF$xQ!tl&FQ1:O1S3yO2S3zQ!ti+3y!ti,EQ1G!s7$S3{!tt3|!t7&!t_%3y!t_,!tY'}!tY0!sh0!sF$~Q1Ri296__sat1pB2129i2:!s6%2!s6$:i2;!s6%3!s6$;i2<!s6%4!s6$<S40Q3uQ2LQ2og00mQS41O1g00n=S42Q!s3']S43Q2Lf1O2S44g00o;S45Q2L!sE$oYS46g010=S47!s;&10hS48g011GS49Q49g011gS4:g012GS4;!|X$132S4<!xu$3O2S4=g013US4>g014<S4?!sL%4_S4@Q2LQ!sG$5BS4A!sZ$aO2S4BO3S4CQ!s-%DO4g015eS4EO7g016EQ!ta&Q4:O2S4Fg016gf0f2Q3oQ2Bg017YS4GO2S4HQ!#c#%189f0f2O2Q4GO3dg018e!t?$Af1O3O4S4Ii2=4__ff!ve$=i2>8__varmap!s8$>i2?5__wit!s5$?i2@4__x!#`3$!uA$!}4$f0!|R$Sf0!uC&J!s-$O3!xR$@f0!}-&i2A7__arith!sv$Ai2B;liafast_de!tB%BO8Q1Np+01FQ2dO2p+01@O6!#=j%!s@'1^O2Q3nO3Q2:g019DS4KQ1d!#]DGf1f0O;S4L!yG$LQ1@Q2T!y'%M!ze$lf2!#3K$4N!#HW&4Og01:d!#^LJHLbf6f5f3g01;nS4PQ!#Jc,Q3@O1S4QO1S4RO1S4SO1S4Tf2O2S4Uf4Q!{4$p-0!tn&!s%,cQ41g01<kS4Vg01=WS4W!yr%>@S4X!yr$SO2S4YQ!s?$Q!s:%3?O2S4Z!s4'=O2S4[O3S4\O3g01>iS4]O2S4^!t0%Q!s/]o!|z$!#gN2Q!}:+1?US4_!th$!s+%!}F$!uo$`f5!s;05O2S4a!v`$@3S4b!{e$O4O4f1Q!si54O2S4cf5Q!sO+!s2/O4S4dQ!~I+1@QS4e!|a,8Q!~:$Q4:Q46!s=9;!t9$!}t%!~H%YO2S4f!}g$g01A5S4gQ4=O4Q4EO7Q30Q49O1Q!t5X!~u%AO2S4hg01A\S4i!tE&2!tE$j!t5Ig01BCS4k!tQV?!u`-PO2S4l!s4'7O2S4mO3S4nQ4g!v2'f!u+&3MO2S4oO3S4p!ts'!t8Af!sl$l!sS&!vYF!uE]j!vy'!$&N920O!#x;24qO2S4rO3S4s!tw$!uLP!wn'O7S4t!wsFgS4u!uTVo!t;$f!t;&g01CKS4v!sX7f7O6S4w!w+zs!x90!sSBn!v@2!|AahQ4iQ4m!st&S4x!su,!s^C!}m-S4yO8!s$/Q4FQ4I!#;d$!#;X$!#;O$!#;G$i2C4__x!#PH$Ci2D4__x3!s4$Di2E4__x4!s4$Ei2F4__x5!s4$Fi2G4__p!#<5$G!#8751@Q2Sf2!#<<%zf0!#Bk&!#|{$!#}e&6f3O2S4{Q2Sf4!}1$O2Q1@f4f6!s1%!sO+Q!{-%|Q2Sf5!}[&}!sS%5f6O2S4~!#S[$1@Q3Mf6O2f9!sg/8!sg%50!s=%!s:$9!sM$8!t8%!tk$7O2S51!#Cp$f7!#DY0!s+D12@!s+$C!s+$D!s+$E!s+$F!s+$Gf0Q3C!#_%,!#~n'3PBLf5f3f>fIfJfVfyp+01FO!wx%A!#?<$Q3lQ2MQ4TQ2!#={&4Q2Qf0O1O2S52Q1bO2i2H1n!w\$H!#<s'!s%%Q!#<y6Q4V!#<V/4QO2S53!#<j0@O2S54Q4[O3S55O3Q4]O2!#;p+S56!#;e&Q!#:B+!{kY!#5<$=!#5<&~O2S57O3S58!#3#/!|xD!#429w!#5JEg01CoS59!s7$!tU%GO2S5:Q10Q1o!uh%;!|}'5<!t\]!#5688O6S5=!#4%F!tT+!tQs9O6S5>!#6%F!v#-?!tTF!#5&I!x\%!wI%5:Q1<O3S5@!uc'!#51I!#5%$!#4y$!#4q$!#4i$!#4a$i2I4__p!#5O$Ii2J4__p!#5O$J!|A<!}'%0!zV&Af2O2Q1?f6Q1@f3!#iU$5!$&o$f8Q1@Q4{!s;$!s8%:!s8$|!sM&C!#3y'5O2S5D!t&&!#^_$!~$$!#3ud!s+$I!s+$Jf0Q1kQ!$?S$3M!#J2&5E!#4<=2fVf}p+01B!#4;6!t~%3Q2QQ4TO1S5FO2S5G!u1$eg01DRS5HQ28Q4UO2S5Ig01E2S5JQ!#JE%5KO6!#5$0!#lC%!$6l&52!#l@&!#4}-Q!#4tAYQ!#4P'S5!sE'5!#5D:RO2S5M!s:&54!#5G&<Q3=!#6S$N!#Is$!st$O!sk3!#5~'54!s}'!#Kh'>O2!#JX&]O2!tV'O!s/4!tq/!#KA@!#JQ0!#J6$f2!s6'a!#JK15P!#K'+3Q2Lf3O2S5Qf5Q4cO4O4!#7Mf!#Gt$!$Q3%2S5RQ!#7R$SQ4g!sD'HO2S5TO!#Jrf@!w1$T!#V_$5UQ4gQ5R!t$K!#HA\!#JU'4O2S5VO3S5W!#JU+5TQ4oO3S5X!#DbG5T!#E7/S5Y!u2~Q4=Q4rO3S5Z!vK$!tqP!#E#'5[!tqy!tc%!#H:I!w9&=!#H:n5V!uY+\!su,!u@\!zJ,!sSAS!u@2!#H{L!#:p:Q!#:E7!#gl%5]f3!#6O$2Sf4!#H^$5^f!#H'0f4O2Q4}O2Q!#Gl$!s?'3!#G[%_Q2Sf6!#HD$5`!#HD$6f3!#Hq04!sS$f8!#H,'8f6O2f4!sL$51!sO&4|f7!sH+7!tr$!#Ib$!#H3df0!#:l,!#:h,p,1Sf2f3fIfJ!#H$&;!#:k0!u:&p,1S!ui&a!vU'5G!#9~$S5bO2e!#:E+3O2Q!s9%5IQ!#:l:u!#:l+!$#e/!#:qP!#9e+[!#:-,c!sP=4Q4\!sP-d!#9[&c!s/3!#:j+!#;L'3Q!#;</e!sY'!s/+d!s8-!#:QG!#:&-!#:V%3!#9}s1!#9}'f!#9}%g!}L$!#9rg!#9d%f!#9d~!#9d$=Q5RO3S5h!#7X0!#7'z!#;&+rO3S5i!tD2!#:<y!t6%!#bI+!sSAhQ!#_EQ!#8IE!#>v4!u=Wh!y+1!sSAg!#8F~!#8F&4N!#4e'^!s0%!#7D&2!#D0$jQ!#Y++2!#7f07!#5P%kQ!#81+7!sI-50!#4{&1lf4f5!#Y116O2S5l!#9K-7!#8\0!#8:q!#Kw'f5!#87$!#6_'!#8:Gu!#8-+!#7@/!#7u9zp,1F!#Yf+!#P8$Hg01FBp,1FQ3NQ3Mf3Q5FfP!#7}0!#5y$!#I<2`f1!#H~+S5m!#5_`C!#?g/S5n!#SnH!#wr&!#FA%o!sl2p!zWI!z<-Jf1O2S5qQ!#?U$1!#>p%r!#OX$s!xG5f0f5!x3%3O3!#Pn23!{3$e!vm@!vXb!#Vh%!~m5!s[E!#69%!#I|$R!va&t!s-$!~B'!v]R5Af!$l:%5]!#z,%2!v`&u!#dJ%!v`7!{k&f2!v`55GQ1l!zZ%!{B$O8!{D'ODi2K3Hb!#?p$Ki2L3Hb!#fM$L!s+$!$%4$7i2M2HM!s2$Mi2N2s!s>%Ni2O1!s=%OQ2:Q4KQ!#z''4MQ4O!#zhJg01GQS5vf6Q1Uf3O1Q4UO3f5O;!~j4!s+%7!s8-N!s+$OQ1>Q2:Q1=!$<70p+01!$UY3!$<R%2f0f1!$h{$5w!$0Q%:f2Q5v!s%8!$G`&!$08'!#q5-H!#py'5xO2S5yO1S5zQ4PQ4T!$4J%!#~2$L!$5:,!$x8$O3S5{O!$<t$3!t,3!$H[$S5|O2S5}O1S5~!s{82e!sh6}O2S60O1S61!s[9g!s[53yO2S62O1S63!s[9\!tz839O1S64O2S65O1S66!sc9_!u_9!sc$7O2S68O1S69!sc9k!sc6~O2S6:O1S6;!s[9n!s[/2TO1S6<!w^>3d!wY%6=!s^'O3Q3lQ2:!y-B!x\8MQ!xI-!x%8M!x%/!wn8M!wn/!w[8M!w[/!w@8M!w@/!v}8M!v}/!vj8M!vj/!vb8MQ!vT,S6!}F$!}C4N!}C:5f3!$s@%!$Fg%!$oq46!$}2%!$jz&6Q!$oH3!sC0!$o#3O2O2!$GA/1Nf9f1O2S6?!u9&R!$GM4S6@!$I$Ep+01S!uR:1f8!uR1!$I;'!s\$O!$I>Mp+01!$^KKi2P2R'!s4$P!#BN0i2Q3Hms!sc$Q!#7h&!uE3M!uE:4f2Q6>!wrA5!wr25!wr?5!wrJ8!#;a$!u{$Q!w~%A!u~1g01HSS6B!wtGR!wt<7!wt>R!wtST!$N7OPf7Q6B!u+>Q!u+:8f6!u+>QO2S6C!u/-!wx58!wx28!wx7!sF1!w{4!ww3:!ww-S!ww%D!v%7S6E!v+1!#6jVPQ5{O2S6FO2S6GO2S6HO3S6I!#6v8P!#6v%S6JO2S6KO3S6L!#7#8P!#7#%S6MO2S6NO3S6O!#708P!#70%S6PO2S6QO3S6R!#798P!#79%S6SO2S6TO3S6U!#7B8P!#7B%S6VO2S6WO3S6X!#7K8P!#7K%S6YO2S6ZO3S6[!#7T8P!#7T%S6\O2S6]O3S6^g01HmS6_!z75P!z7:7f5Q6^!z8/!%'rGQ6^Q6^!%'t&6`!zl%Q6^!t:$O2S6a!s9$LQ2M!s+$OQ2PQ!%&P&!y6WV!#<z%S6bO2S6cO3S6d!y39V!y3+eO2S6fO3S6g!y39V!y3+hO2S6iO3S6j!y39V!y3+kO2S6lO3S6m!y39V!y3+nO2S6oO3S6p!y39V!y3+qO2S6rO3S6s!y39V!y3+tO2S6uO3S6v!y39V!y3+wO2S6xO3!%-a<!#Hg,1!s+$2S6y!#3l97O4S6z!#3O/7!#3o4S6{!sI3!%,d46|Q6@O!#3F%}O2S6~O2S70O2f2Q6_Q6`Q70Q6_!#KLJ!zM+;Q1?g01IHQ6^O1S71!uB$yg01Ja!{06O4S72!{5%O3S7!{j%{!{z$S!#JF3!$<U$8O1S74!$<N,75O2S76Q3MO3S77Q1=!${y20!${y'S78!sC+!{nWR!{n'79O2S7:O3S7;!{n9R!{n'7<O2S7=O3S7>!{n9R!{n'7?O2S7@O3S7A!{n9R!{n'7BO2S7CO3S7D!{n9R!{n'7EO2S7FO3S7G!{n9R!{n'7HO2S7IO3S7J!{n9R!{n'7KO2S7LO3S7M!{n9R!{n'7NO2S7Of1O4!%$I/!{W$6S7PO2S7QO2S7RO2f8Q6[!$q/$8Q6X!s0+U!s0+R!s0+O!s0+L!s0+I!s0&!#6<&2dsp+01GQ5yQ6G!#XZ,!#\F2!#jj,!#[rD!#Wc%C!$4P%5xO2S7SO3S7!#jN'!#Wa?!#WX%4JQ1lQ4J!sg&UO2!#WA$!$RN'!#W7/!u2e!u+$7T!#lO$7V!#gl1!u#F1lQ7U!#PH$7Wf0!t~@O7Q5}Q6J!w:{|O2S7XO3S7Y!w:Y!sg$Z!w:~!w:-Y!w:&[!w:YZ!w:&\!w:E60Q6M!w:z1}O2S7]O3S7^!w:X!sg%_!w:~!w:-^!w:&`!w:Y_!w:&a!w:F2Q6P!w:z3yO2S7bO3S7c!w:X!sg%d!w:~!w:-c!w:&e!w:Yd!w:&f!w:F5Q6S!w:z64O2S7gO3S7h!w:X!sg%i!w:~!w:-h!w:&j!w:Yi!w:&k!w:F8Q6V!w:{7O2S7lO3S7m!w:Y!sg$n!w:~!w:-m!w:&o!w:Yn!w:&p!w:F:Q6Y!w:t!u4%q!#7kX!u1$r!w/~!w/-q!ty&s!w/Yr!t|&t!w/E2TQ6\!w/lC!vyR4J!vn~!vh&!v`T7r!z^F_Q71Q7Rg01Kig01M;!#MX%6^p,4HRC0g01NFS7u!s>'[!w1$]Q!s8,X!{L$Z!s8-UQ68Q6W!s8-RQ65Q6T!s8-OQ62Q6Q!s8-LQ60Q6N!s8-IQ5}Q6K!s8+!#OD&yQ6Hg01OQ!s7%!$}h%?Q1@Q5y!#L5$f0O2S7vO2S7wQ1DQ7vQ1lQ5yQ2QQ!$Mq%!#Lb3Q!#ns'S7xO2!$%I$O2g01PZS7yQ2M!sa&7:O2Q2M!tA3!s_$zO2S7{!tA$z!tA+!$\U%7|O!$:]'f0Q4TQ5JQ4TQ79O2O6!su3!sX$}O2S7~!su$}!su&5FO2S80O2S81O2S82fKf2g01Q6S83Q1?Q!tM+!sK%4!#f8$!tc2!|h$85!ud$86g01Q]S87Q7{Q84!sR32Lf!#{@$6Q1~O1S88O2S89!v9$RFS8:Q7{O1g01RdS8!zn$2LQ1D!s^0D!s=&8:Q1Df1f0O2O1i2R1y!sH$!%ZJ$6S8<Q7zQ7zQ!%&6$!vm$8=Q80Q89g01SIS8>!sp&!s%/1l!t;/!s19!sJ$Q2L!t%%g01S!t1$!s1$TRQ1l!td&4O2i2S1m!s]$S!wt%S8?!wA$y!tf&5yO2Q5FQ88g01U6!#`:&!s%%Q!s%$!t]9M!sg&!y&'!s>&4TQ1~!sA&!w`%@O<S8AOBS8BO<O6f0O4Q!wn$U[S8Cp!%1,'8DQ1kQ1!%'o$!s7$E!s4&3!#@P$!#]E'S8FQ3qQ3sQ3wQ3xQ3zQ3|Q3}Q3~!%+=&aO2S8G!%+5+1aO!%+5'!$YL1S8H!%+&/1a!%+&38I!%,]0!sh/!sF$J!tF'JO2S8K!tF-J!tF,K!tF3L!tF1J!tF5M!tF1K!tF3NQ8C!%2N18!%ij%!s=+O2Q!vh,k!tR3P!xZ'!#7v1!$0`E!$r@U7TQ!$M:MRQ4iQ7!$N^&!$1N-!tI95p!swG!#=h$5o!$1Z/7S8Q!$1_HS8R!vQ&!#5<$7U!#p1$Df1Q7WO!$`u$Q5sQ1Df2Q1lQ5r!$1-%O2S8S!x--!$1q%S8Tf0!#6$%>O2p,2spf;O3S8U!#;&$i2T8!%2s$97!s8$Ti2U!s8'8!s8$Ui2V!s8'9!s8$Vi2W!s8%200!s8$Wi2X!s8'!#<+$Xi2Y!s8'!%3g$Yi2Z!s8'!$3M$Zi2[!s8'!%3k$[i2\!s8'5!s8$\i2]!s8'6!s8$]i2^3Hx!tG%^O2i2_2Hx!s4$_!ve$_!#35&0!%+P,!#?9=!zAm4!#GR2!$is83O6S8VO7S8W!$<4IhQ4gQ!#__'S8X!yfHGS8Y!uv&!$td'0O2f1O2S8Z!~W'l!$<6$!#5,$[!#`6$8\!~l0!yd%GS8]f0Q3C!y]%XO3S8^!y]%!s+$BS8_!$sH27|!#5$%!#8n$`!w[y8V!v^B=Q!$m`/8aO7S8b!wCI!#a{$!$m3,!w@G!w=+f1Q1@f0!$kl%S8c!w=$lQ8\Q1!$kN3!w0+f0Q3B!w,$p,3HspO3S8d!w11eQ1@Q80!$j+$S8f!#BT%6HO2!#Ag%6GO2O6O8!#C~,}Q7vO2S8g!#Ct,}!#Ct@!#lR%8hO2S8i!#Cw+Q!#Cr/=!#Cr/}!#?y%j!#AW,}!#Ch+8k!#Ch9<!#Ch-}Q7}O2S8l!#C^,}!#C^%mO2S8nO2S8ofKf2Q!#CY$!t>+!sF%p!#6,$!tT2!#:g$!wT&rQ87Q8jQ8p!sM3!#CD$sO2Q8:Q8jO1Q!#C:<!#Bm'8=Q8mQ8sQ!#B]^8?!u^$}!#A{&}!#A{&Q!#@x$t!#@x+rQ8DQ!#@?=8GQ8HQ8IQ8JQ8KQ8LQ8MQ8NQ8OQ!#=3~!#=36Y!#=3T[!#=34!#<7LuQ!#<7/Z!#<7,\!z}$!#;u8vQ!#;`&!s+$T!s+$!s8%V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^O!#;>$!#:3n!#9#Q!#mL&S8w!#9#Jx!tj&!#8n-8[!#m`$8y!#8d8zQ!#8V2{!#8V28k!#8V/|!u~c!#7bJ[!#7b\!#7Q+y!#7Q>Q!#7?2}!uf$m!#7?&~!#7?&KO2S90!#7B&JO2S91O6S92!#7H-60!#7H$93!#7H+60!#7HA!#|I$94O2S95!#7H:@!#7H-60!#7H$96!#5K+!t5$!#7H%97!#7H9?!#7H,60!#7H$98!#7H+60!#7H$99O2S9:O2S9;!#7H,!t>+!sF%<!#7H$!tT21~O2S9!#|G$9>Q87Q96Q9<!sM388O2S9?!#7H$96!#7HK99Q9?!#7Hb60Q60!#7H%60!#7H09@!#7H'9>!#7H~!#7Hp^!#7HT`!#7H]9AQ!#7H/_!#7H,a!#7H<9B!#7H~!#7H~!#7H7!#yZ&S9C!#7HI9D!#7H81!}A$E!#7H79F!#7H29G!#7H297!#7H-9H!#7H~!#7H-`!#7He9E!#7HN9I!uf$9!#7H%9J!#7H&NO2S9K!#7H&MO2S9LO6S9M!#7H/2!#7H%N!#7H,2!#7HA!$4@$9OO2S9P!#7H:C!#7H/2!#7H%Q!#5K,2!#7H,R!#7H9B!#7H-2!#7H%S!#7H,2!#7H%TO2S9UO2S9V!#7H-!t>'!sF%!&,a%!tT2!#7H$X!uK%YQ87Q9QQ9W!sM3!#7H$Z!#7H%Q!#7HLTQ9Z!#7Hc2Q62!#7H&2!#7H1[!#7H+Y!#7H~!#7Hpc!#7HTe!#7H^\Q!#7H/d!#7H,f!#7H=]!#7H~!#7H~!#7H7!$,h&S9^!#7HJ_!#7H83yO2S9`!#7H8a!#7H3b!#7H3R!#7H/c!#7H~!#7H-e!#7Hf`!#7HOd!uf$T!#7H&e!#7H&QO2S9f!#7H&PO2S9gO6S9h!#7H/5!#7H%i!#7H,5!#7HA!$D7$9jO2S9k!#7H:F!#7H/5!#7H%l!#5K,5!#7H,m!#7H9E!#7H-5!#7H%n!#7H,5!#7H%oO2S9pO2S9q!#7H-!t>'!sF%r!#7H%!tT1!#7H$s!uK%tQ87Q9lQ9r!sM3!#7H$u!#7H%l!#7HLoQ9u!#7Hc5Q65!#7H&5!#7H1v!#7H+t!#7H~!#7Hph!#7HTj!#7H^wQ!#7H/i!#7H,k!#7H=x!#7H~!#7H~!#7H7!$9v&S9y!#7HJz!#7H864O2S9{!#7H8|!#7H3}!#7H3m!#7H/~!#7H~!#7H-j!#7Hf{!#7HN:0!uf$o!#7H%:1!#7H&TO2S:!#hP'SO2S:3O6S:4!#7H/8!#7H$:5!#7H,8!#7HA!$T-$:6O2S:7!#7H:I!#7H/8!#7H$:8!#5K,8!#7H+:9!#7H9H!#7H-8!#7H$::!#7H,8!#7H$:;O2S:<O2S:=!#7H,!t>+!sF%!&gC$Q!tT21~O2S:?!uK%@Q87Q:8Q:>!sM388O2S:A!#7H$:8!#7HK:;Q:A!#7Hc8Q68!#7H&8!#7H0:!$&P+:@!#7H~!#7Hpm!#7HTo!#7H]:!%0K'!#7H$n!#7H,p!#7H<:D!#7H~!#7H~!#7H7!%s9':E!#7HI:F!#7H97O2S:G!#7H7:H!#7H2:I!#7H2:9!#7H-:J!#7H~!#7H-o!#7He:G!#7HOK!uf$;!#7H&L!#7H&WO2S:M!#7H&VO2S:NO6S:O!#7H/:!#7H%P!#7H,:!#7HA!$c}$:QO2S:R!#7H:L!#7H/:!#7H%S!#5K,:!#7H,T!#7H9K!#7H-:!#7H%U!#7H,:!#7H%!uV$!ui$X!#7H-!t>'!sF%Y!#7H%!tT1!#7H$Z!uK%[Q87Q:SQ:Y!sM3!#7H$\!#7H%S!#7HLVQ:\!#7Hc:Q6:!#7H&:!#7H1]!#7H+[!#7H~!#7Hpq!#7HTs!#7H^^Q!#7H/r!#7H,t!#7H=_!#7H~!#7H~!#7H7!$RE&S:`!#7HJa!#hV9!|D$!#4Q7S:c!#7H3d!#7H3T!#7H/e!#7H~!#7H-s!#7Hfb!#7HOf!uf$V!#7H&g!#7H&ZO2S:h!#7H&YO2S:iO6S:j!#7H-2T!#7H%k!#7H+2T!#7H@!$st%:lO2S:m!#7H:O!#7H-2T!#7H%n!#5K+!t5$!#7H&o!#7H9N!#7H,2T!#7H%p!#7H+2T!#7H%qO2S:rO2S:s!#7H-!t>'!sF%t!#7H%!s<'6:!u@%uQ87Q:nQ:tQ!tp2!#7=$v!#7=%n!#7=LqQ:v!#7=b2TQ2T!$KK&T!#7=1w!#7=+u!#7=~!#7=R5n!#6kGq!#6k^x!vi'?Q5q!#6d%r!#6d=y!#6d~!#6d~!#6d6!$^0'S:z!#6dJ{!#6d28[!#6Y8!#WE3:!#WE3:o!#6Y/!#WE~!#WE/q!#6Y/S;0!#6\U:b!#6TI;1!sU$q!#6T%;2!#6T&]O2S;3!#6T&\O2S;4O6S;5O8O5Q6_Q73Q7Qg01VLQ72Q6^O2!s<$7Q7P!#6u+76Q7vO2!#6r+!%/~$!$]Z&WXS;6Q7OQ7MQ6<f1Q;6Q7LQ7JQ6;!s4&IQ7GQ69!s4&FQ7DQ66!s4&CQ7AQ63!s4&@Q7>Q61!s4&=Q7;Q5~!s4&:!%0S'f1fJf1!x:%!~qs!{;A@Q2!$n\,75O2O3S;7!#CFS!$RT$;7!$RT0!#3dS!#3a+1@Q2SQ4J!tb$S;8!#CY+1lQ;8!ww+!#3{7!$RO'3!$RO&!%]M1O2O5!s$1!#3X/77eQ1=Q78Q!xx~!xx;0!ti?O4!s$%Q6_Q6aQ6~Q7yQ1=Q6F!{F&!%@LI7x!%V-$8i!%Ul$95!%UR$9P!%U8$9k!%Tv$:7!%T\$:R!%TB$:mO3S;9Q5yQ4TQ7vO5!tC,;9Q5}Q4TQ8h!s=260Q4TQ94!s=32!s=$O!s=35!s=$j!s=38Q4TQ:6!s=3:!s=$QO5!s:,2T!s:$lO5!y;%!s$'i2`2r!&f;$`Q6_!sW&6^!uE&6G!t&/6^!uE&6JO5S;:!s@0!uH%6MO5S;;!s@1!uK$6PO5S;<!s@1!uN$6SO5S;=!s@1!uQ$6VO5S;>!s@1!uT$6YO5S;!s=-!uW%6\O5S;@O2S;AO2S;BO2S;CO2S;DO2S;EO2g01X`S;F!s]$[!u]+!$nY%!s>&X!s>,!$n_$!s>&U!s>-8Q6W!s>'R!s>-5Q6T!s>'O!s>-2Q6Q!s>'L!s>-0Q6N!s>'I!s>,5}Q6Kg01YnS;G!$n|+!sF+!#5p+!#;%=!#:_?TQ4>Q!%9nNM!s]$UQ7U!&e63!#3P-Q8_Q8fO8!s-%Q8{Q92!&'&580Q5}O2S;H!s4$kQ5yO!&'$6!uU>!%y2U!$W^$!%8H,!sS@[Q!$\P-!vCH!uR$7WQ7ZO2!s1$\Q7U!uO%!vP=1xQ!u}&m!u}&eQ90Q91O6O=!vf&9GQ9M!vf960O2S;!$7g$7!vf~!vf5^!vfI`!vf^_!vf&a!vfJ!$:f&!vf+KQ9L!vf/bQ9h!vf:2O2S;J!sg$R!vf~!vf5c!vfIe!vf^d!vf&f!vfJ!u}%T!vf,fQ9g!vf/}Q:4!vf:5O2S;K!sg$m!vf~!vf5h!vfIj!vf^i!vf&k!vfJ!u}%o!vf+:2Q:3!vf-:IQ:O!vf:8O2S;LQ!#lQ$!vf~!vf4m!vfIo!vf^n!vf&p!vfJ!u}%;!vf,MQ:N!vf/dQ:j!vf::O2S;!#_o&!vf~!vf4q!vfIs!vf^r!vf&t!vfJ!u}%V!vf,hQ:i!vf/}Q;5!vf92TO2S;N!sg$o!vf~!vf4!%5l,!sS@q!vf]4J!vf&r!vfJ!u}%q!vf+;3Q;4!vf$6_Q;:Q;EQ!#E<+!#G\%!#E<3!s>'!#E<2!s>+!#E<1!s>+!#E<1!s>+!#E<1!s>+!#E<$G!%5/%!s>+!#DtdYQ4>Q!%SPN!#Dt$ZQ7Z!#DtA{Q8~O8!s-%!#A4<m!#A4%OQ!#A4%}!zT~!zT+[!#A4TY!zTU\!#A4/Z!zTG!u}%9!u}&!#A4/!vf%!#A4:m!#A4%PQ!#A4%!vf~!vf3!#A4O!vfY!#A4,!vfH!u}%T!vf,!#A4+!vf%!#A4:m!#A4%QQ!#A4%!vf~!vf3!#A4O!vfY!#A4,!vfH!u}%o!vf+!#A4,!vf$!#A4;m!#A4%RQ!#A4%!vf~!vf3!#A4O!vfY!#A4,!vfH!u}%;!vf,!#A4+!vf%!#A4:m!#A4%SQ!#A4%!vf~!vf3!#A4O!vfY!#A4,!vfH!u}%V!vf,!#A4+!vf%!#A4:m!#A4%TQ!#A4%!vf~!vf2!#A4P!vfX!#A4-!vfH!u}%q!vf+!#A40;Q;D!#A4+!#aP&!#A42!s>+!#A41!s>,!#A40!s>,!#A40!s>,!#A4$G!%O7&!s>'!#@td^Q4>Q!%i2N!#@t$_Q7_!#@t@9GQ9JO8!s-%!#=4;99!#=4%U!s4$RQ60!z<~!z<+`!#=4T^!z<Ua!#=4/_!z<G!u}%T!u}&!#=4-!vf&!#=4999!#=4%V!s4$m!vf~!vf5!#=4O!vfY!#=4,!vfH!u}%o!vf+!#=4+!vf%!#=4:99!#=4%W!~e$9!vf~!vf5!#=4O!vfY!#=4,!vfH!u}%;!vf,!#=4'!vf&!#=4999!#=4%X!sg$T!vf~!vf5!#=4O!vfY!#=4,!vfH!u}%V!vf,!#=4'!vf&!#=4999!#=4%Y!sg$o!vf~!vf4!#=4P!vfX!#=4-!vfH!u}%q!vf+!#=40<Q;C!#=4,!#wD%!#=43!s>'!#=42!s>+!#=41!s>+!#=4$G!%e?&!s>'!#<tdcQ4>Q!%zlN!#<t$dQ7d!#<tAbQ9eO8!s-%!#94<T!#94%ZQ!#94%2!y|~!y|+e!#94Tc!y|Uf!#94/d!y|G!u}%o!u}&!#94/!vf$!#94;T!#94%[Q!#94%!vf~!vf3!#94O!vfY!#94,!vfH!u}%;!vf,!#94+!vf%!#94:T!#94%\Q!#94%!vf~!vf3!#94O!vfY!#94,!vfH!u}%V!vf,!#94+!vf%!#94:T!#94%]Q!#94%!vf~!vf2!#94P!vfX!#94-!vfH!u}%q!vf+!#940=Q;B!#94,!$18%!#943!s>'!#942!s>+!#94$G!%wG&!s>'!#8tdhQ4>Q!&0NN!#8t$iQ7i!#8tA}Q:1O8!s-%!#54<o!#54%^!#54&5!yd~!yd+j!#54Th!ydUk!#54/i!ydG^!#54&5!#543!vf%!#54:o!#54%_!#54&!vf~!vf3!#54O!vfY!#54,!vfH_!#54&5!#543!vf%!#54:o!#54%`!#54&!vf~!vf2!#54P!vfX!#54-!vfH`!#54&5!#546>Q;A!#54,!$?+%!#543!s>'!#54%G!&,O&!s>'!#4tdmQ4>Q!&:0N!#4t$nQ7n!#4t@:IQ:LO8!s-%!}4<:;!}4&a!}4'8!yL~!yL+o!}4Um!yLUp!}40n!yLGa!}4'8!}43!vf&!}4::;!}4&b!}4'!vf~!vf2!}4Q!vfX!}4/!vfHb!}4'8!}47?Q;@!}4-!$Hx%!}4'G!&7W&!s>'!|teq!|t$q!|tSrQ7r!|tBdQ:gO8!s-%!y4=V!y4&c!y4':!y4~!y4+s!y4Uq!y4Ut!y40r!y4Gc!y4':!y43;G!&=V%!$Nf&!xke4CQ4>!&AgO!xk$!&Aj$!xkA}Q;2O8!$VX&!s$%p,2rap+01IO6Q6aeQ6_Q6yQ6}!u:$!&p?0!{i&v!&l/$!{f$x!s;'s!s;&6:Q6u!s;'p!s;'8Q6r!s;'m!s;'5Q6o!s;'j!s;'2Q6l!s;'g!s;'0Q6i!s;'d!s;&5}Q6f!s;%!$PV$!s>'yQ6cf2!wOI!$_G9y!$d[+!%?MC!wI$@Q1Af0O2S;d!s3&1O2S;e!$]H-f0f7f3O2!wZ/S;f!tw%!'lS'!$f`&!s%1!'u&-!'eN@6Q!+1P65Qf6!'eV/6O2f4!sQ/O!v4E!~2V!'KZ%U!{3+!$o49=!smH!$hd+g!~Q$!wk+!$pIP!'sQA!'bP$!'t|{:O6!~_B!&QK$!'VF$VO2Q5VO3!ta~:f;!taC!'T8%!tNM!'cI,;g!'Pgbi2a4__x6!s4$!$`c$G!s+$I!s+$Ji2b4__p!++H$b!|XB!#8T$1lf0!}Y%hQ2Sf3!&5$$;!+^+$f6Q1@Q;hQ1!,&=%!'v@&f4!'v?21lf7!'Q=$!s>+<Q1@Q5k!s8'5l!sN&5f6O!'vIi!,'6$!'vO/!s+$b!'vU'5E!,+\'7O2!'vT:Q2Qf6O1f7f2f^p+01Fp+01Jp+01NO?!#4V0j!#6O%8YQ!&8$/^O3S;k!#9^/!#?7'8`Q!&3r+cO2S;l!$r1&bO2S;m!'c+8lf6Q2Qf5O!wg$n!&J9$1@Q7|!'T]&!#?n+!xS1!#882!'R;+5QO4S;o!#5:|!'N8%!+?f$S;!+:4&S;q!$qfW5!+:N$!&>\B5O6O7O7S;r!}H,!u9]!$r9$pQ7SO3S;s!#BgG!s[&sQ57!#4T$!'\B/!~OR!+6y0!x}%;hQ4z!|i$Q1@f2f0O2!'lY$S;t!yH,1f!s8$uQ1lQ;i!&@#$;v!yN%1lQ;vQ1~!&@\$!}6-!|v7Gf0!~7'!|,&!}l',2sp!|@-O5S;w!{^0!t[+5Q2Qf4!z}%x!z}+80f!#U2&lQ;m!#Dn$fQ!|h,xQ8zQ!|Z<|Q!&,5+fO2S;y!|Z'eO2S;z!|Z8;n!&8b$1@Q8k!|LR!|<E!z4rXO3S;{!z4O{!z4v!yl+!yc,|O2S;|!yc,|!ycLQ!y98;x!w\,m!y'+yQ;z!y'49DQ9F!y'<9HQ!%zp+iO2S;}!y''hO2S;~!y';60!tM%97!y'~!y'h]O3S<0!y'N<0!y'~!y',1}O2S<!,Ks&lQ<1!y'e!w\+9!y'+}Q;~!y'5_Q9a!y'=cQ!%pS+lO2S<!%`1'kO2S<3!y'<2!tM&R!y'~!y'hbO3S<4!y'O4!y'~!y',3yO2S<5!y',5!y'f!w\'T!y''<2Q<3!y'5zQ9|!y'=~Q!%f6+oO2S<6!y''nO2S<7!y'<!uD&9m!y'~!y'hgO3S<8!y'O8!y'~!y',64O2S<!+Ne'Q<9!y'f!w\'o!y'+6Q<7!y'4:FQ:H!y'<:JQ!%[q+rO2S<:!y''qO2S<;!y'<!'vF%:9!y'~!y'hlO3S<<!y'O<!y'~!y'-7O2S<=!y',=!y'f!w\';!y'+:Q<;!y'5aQ:c!y'=eQ!%QT+uO2S<>!y''tO2S<?!y'<:!tM&T!y'~!y'g57O3S<@!y'O@!#?:~!#?:+~O2S<A!y',A!y'f!w\'V!y'+>Q<?!y'5{Q:!#95<:~Q!%H'+xO2S<B!y''wO2S<C!y';!,\j$@Q:o!y'~!y';;q!xKA<@!x@}!#\:$@Q<A!x,`!v^+q!x,+BQ<CO6O=i2c2Hd!tU$c!s+$8i2d2H!s2%!s>%!%WO$!'|6$2Q1?Q!'X?$6{Q6|O2Q6Ef1!'Xi69!'eW1:!'jQ>:!'jQ7!sf0;!sf?;!'f<6!'ZQ8<!tf2<!'g?A<!'g?E>f!'g?+Wf1O2S<!'g?7f0!sZ,=!uF?>!tC76_!uF7?!uF2?!'\n5<E!sI3!'\n4<F!uL3A!uL-Z!uL%G!uL1S<HO2S<IO2f5Q6_Q<EQ<If1!s1$FQ<Hf0f!#s0%i2e3HK!+3%$ei2f3HK!}}%f!''e$n20!,jU$1012!s/$00i2g1H!sK$gi2h3HK!zB%h!sX+1!sX3!#tB-i2i3Hfr!sY$ii2j2HK!s2$j!s+$Qf3f0f1O7!t-%!s:%i2k2p!{a%k!s+$O!s+$5!+&k?1OQ1<Q2?!,7=&<Q2?O2dO3Q1=eS<J!%E6%2AO5Q!+&vM!+&L:!'{>+!+%q93R!sH+!+%^93U!sH,!+%K83X!sH,!+%083[!sH,!+$m83^!sH,!+$Z83a!sH,!+$R83!+#2'!~,<4!{e24!u3$!|e:4!u-$!'w@81MQ2BQ2bf0Q!,j$%^!s/&3R!s/'U!sA'T!s/'X!sA'!s/+[!s/'!se+aQ!,jE6O2Q2rO3S<K!tn,7!|t%L!uw&Pf1!'vj2!'}QIQQ!z71!'x[+!'vU6!'vI/!,pk2!vm6!sF1[!#5t6!uL+2tQ!'u{8!s$'!|q$!'x~'O!#o?>!}M$1!}M$1125g01[JQ1!,xP/g01[lS<MQ!'3m%!,xj,<NQ1!,T@,!,&i$<OQ2CO3Q2CQ2BQ<MQ<NQ<O!w+JO!'|a:Q2BQ1=f3Q2EQ!,x_9!'zu6!,cIM!'~h2!vr>5O2f1Q<Ng01\PS<Pg01]1S<Qg01^9S<!,k&+g01_?S<Sp+01Mg01`!%^_$cQ2Lp,1S!s0%!#re'!s5'A!s/;!}X&!s3'3len!s?+bufp!sU&2T!spD!s/-!x++2oQ2LO1!|f6!s$+S<Tg01``S<UO3S<Vg01agS<W!si&g01boS<XO4S<YO3S<Zg01d3S<[Q2rg01e;g01em!,ub&3O!,4Z$g5S<\!,7_0!s%^4TO1S<]O1S<^O1S<_O1S<`O1S<aO1S<bO1S<cO1S<dO1S<eO1S<fO1S<gO1S<hO1S<iO1S<jO1S<kO1S<lO1S<mO1S<nO1S<oO1S<pO1S<qO1S<rO1S<sO1S<tO1S<uO2S<vg01h=S<wQ1AO1O4S<xQ2cQ<QQ!v$'iEQ<uQ!sG-y!sG%g01j7g01k?S<zQ<uQ3:!'r}01Q1Z!'ru,<{O3S<|Q<zQ!va>!ti%}O1S<~O1S=0O1S=1O1S=2O1S=3O1S=4O1S=5O1S=6!~E$aO3S=7O2S=8!ti+lE!ta&3@!t=6!sd%9O1S=:O1S=;O1S=<O1S==O1S=>O4S=?!u~2mMS=@!u~'g01n?S=AQ1aQ=AQ3yQ=>O2S=BO2S=CO4S=DQ2oQ<QO1O3S=EO3S=FO3S=GO3S=Hf<Q1!,N0$1oGS=IQ<YQ<vO2Q!s1&!w3&2S=JO3eQ!}]-!sE$xO4eS=KQ<P!to$ZQ<yQ=!%]PIe!#R[T!,0X%!#LS&S=L!#MM&g020K!swV=Q4>Q4!$LE'6!$58GD!$58&=M!v\%f1!,O6%20o!#8{3@f0p,1Sf=O!$5E/!'yd&L!w1'uO2S=NQ=JO3O1!w15y!w1$O!w1,=8Q=FQ3l!#4l&!$+>+p,1SQ<{O2S=Pf!#kN%3mQ3;O2O2i2l1z!uC$l!wn-!wq5!%q2E!#WeV!+kW$t!#WWG5R!#R21!#Y0_!$3R%!,-@&<{O2O3S=Q!t2$@!t>'BO3S=R!#YFM=!s[%!#Z4+!t0+3:!t0%S!#TBQ!wW&!x<'f0!+[D$=TQ5!$M&$!'PY%!+[g,1!x]&U!$#F%@Q1lQ4z!$2%$=V!sI%3:O2S=WO!#Tp7!$A]%!zh$I!%s>0Q!+IK%AO2S=Xg021L!+I%$=YO6!tR+Q=N!tS$!s1$!{8$=6O2S=Z!s_$!tc+=Z!'O^%!sW$!vA$!#Ua$!{U1=8!{U$[!{U-?Q=Eg021m!sO,3;Q!,oD-!s0,fW!|#&!#=@,!$DL&!sK,0O3!{o4!$F$Z!#3O$!'_%M!,QR$!tR%!#3+$!#DU,!$F'03h!uZ/EQ1Gg0237Q1~Q2QQ3@!&4}$S=\O2g023T!sT-=\!#73_!$1d9y!v'Ei!,2C,0Q1I!#9u$]!#7`'^O7S=_!~/,!t8l:O1!%|{'S=`!}'E!wT$?Q;dQ1Df0Q1KO2S=!|F$b!s>$e!%|p$3{!|G3!wx/p+01NO2S=c!x$/O3O6O8Q26Q42!-0H$=dQ=d!#L%%27Q=dO1g0247!,xR,U!|P'S!s{$Q<VQ!#D['Q<XO4S=eQ<uO2!|L%1Q3@O4g0257S=fQ=d!~z$!,dw'25Yf0O1Q=IQ=eQ=!,-{$2i2m2bs!uv$m!}47?!}4$g!}4-!#?+'!|g8!,d@$26VS=hQ1a!#;c$i!#Ip%l!sY7=M!}1O!z]9!#>=+Q=L!xUG=!#NO%f1!x8=f!|Y$j!}70!uK$!#O+/=kg027^S=l!s@0Q1R!uD$!uA3!$Jz$!#3QI!#@s$B!#3QA!#Pi&aO2f!'U&$Ai2n7!,]H%!s7$n!v{`!}SE!u<>g028lS=m!}O$;O2!#=_/!~2H;!#;|K!xH$!}b$1@g029OS=nQ1qO1f!&/e+q!}s3Q!}`24S=oO6Q=hQ3y!xX1pQ=l!s;0!xSm7b!xSI3y!xS,!xH~!xHHQ!xC%=]!xC3=^!wqQQ=nQ1K!wl0K!wlFqO6!v4&!}L%=pO2S=rO2eQ1DQ=J!#?c&CO2S=s!#536DO4eg029l!#52$O2S=tO6!s$'g02:MS=u!sZ0!#N?%xQ=HO3O4S=veQ=vg02;TS=w!sB$!t3-=eO3S=!#Qu&=D!s/'!#O/&!#P+&Q!#Qx&Q<x!#Nc+!#V4%=yO3S=zf0O4Q!t\/=eQ=zO4S={eQ={Q6_!#^D'!#[R%hO2S=|Q1!-e{,?!sJ3iO2S=}!#kA1=~!sP5!+j5%!-Q2$O2S>0!#lA0>1!sZ<]!sZ+!#`#%!-e,&S>!ta7dO2S>4Q3nO3S>5Q3uO2S>6O2S>7O2S>8!,k3$MQ6_Q=~Q>8!#eq$6_Q>1Q>7p+01K!s4$3Q>6p+01J!s4$5Q3uf8Q1R!#kX+!tJ,!vD$!#<Y+O!#<Y5>9Q<uO2!ve1!vX$Q=IQ>9Q<\Q=4O1S>:!sL3!vI$!sL-3O1S>;!sL42!sL12O1S><!sL44!sL+g02<bS>=Q=6Q<wQ1aO1O2S>>!sY&3u!#_f+S>?eQ>?eg02=jQ>9!w0&cg02?2S>@!#7N$?RS>AO2S>Bg02@ZS>CQ2LQ>AQ1QQ<uO4Q2cQ>BQ!s=,WQ>:!s=6[Q>;!s=6]Q><!s=6GQ>>O4Q2oQ>B!#^~-S>DO3S>EeS>FQ>E!{F$?Q1kQ1Dp!-c36!s%~!s%g;O!,f/->G!s1,H!s@/!s$7S>I!sIC!s$AS>JO1S>KO2S>L!#fR$1?Q1tQ1D!#dm+!sE%MO2S>N!sH'!&]l$!y&$O!#6j%!sM%PO2S>Q!sM&!sB+1FQ7!{i$RO2S>SO2S>T!sJ6>HO1S>UO2S>VO2S>W!t=/!~}'2S>X!-oW$last!,Z>$>YO2S>Z!sU13lenO2S>[!sT$3len!t2$IO1S>\O2S>]O2S>^!s['!-pT/!yY$>J!vB%_O2S>`O2S>a!uv02TO2S>bQ1DQ2T!uv&cO2S>d!uR6!x_,!-eu$Z!wN1eO2S>fO2S>g!s`$g!si32^O2S>hO2S>i!sB3!tp%jO2S>k!tp'C!sB$!#?w'!sI%lO2S>m!u;/g02A:S>nQ2LQ3=Q<UQ1AO4S>oO2S>pQ1DQ>o!sc&qO2S>!-o6/Q!s^&!,S9$!sc,sO2S>!y[$>s!sc&uO2S>v!sc7>!s^,wO2S>x!s^$w!s^&yO2S>z!s^7?!s^,{O2S>|!s^${!s^&}O2S>~!s^7@!s^+?0O2S?1Q1DQ?0!s^%?2O2S?3!s^64Q!s^,4O2S?5!s^$4!s^&6O2S?7!s^7R!s^,8O2S?9!s^$8!s^&:O2S?;!s^7S!s^,<O2S?=!s^$<!s^&>O2S??!s^7T!s^,@O2S?A!s^$@!s^&BO2S?C!s^6<]!s^,DO2S?E!s^$D!s^&FO2S?G!s^7^!s^,HO2S?I!s^$H!s^&JO2S?K!s^7_!s^,LO2S?M!s^$L!s^&NO2S?O!#=z$?PO2S?QO2S?RO2S?SO2S?TO2S?UO2S?VO2S?WO2S?XO2S?YO2S?ZO2S?[O2S?\O2S?]O2S?^O2S?!t'$`O2S?aO2S?bO2S?cO2S?dO2S?eO2S?fO2S?g!&X1$1kQ>L!$6~0!#Xqm8VO7S?h!#H:+!'6dJ?i!t\&1?Q;df1O2S?jQ!$v?0!s+$GS?k!$`1$5a!,b[$?lp,1Sp+01D!#`R1!u\x!'y6B!#fl%!#O1+S?m!v-,!#OkD!#dv$>KO2S?n!#Zr&?o!vfI!vc+f1Q1@Q=T!'yB&?p!#K5$>K!#d75Gf0Q1k!vd:!&VA$>NQ?g!yV$tQ>!%n9&?iQ!wS%v!$mx++01@!wM:!$qJ6!,OY1Z!,Nu&N!,P'/?q!sP&?q!x7'O!,b&;`f4Q5Q!-,m4c!${7-!${C0!xyD!,~jB!$voQ6O6Q!,py^w!#ldJm!$y0j5=Q!,oyQ?o!$xFa!$x2/!yU9!#kN$5_Q5u!#m;$!$m1%Q1?f5Q!,n{&7!sK$j!$wJ,9Q5CO2Q5DQ1Df5!{{1!$/$<!$w;:!,nX85E!$vl2!,IG'LfX!|6$!||$p+01HO<!}%6QQ?f!s/$OQ>Pg02AVS?r!um$@g02BD!s1+C9O3S?s!#9r%tQ3og02C^g02DDO2S?u!sw&TQ?e!sw'SQ?tQ!s@+WQ?d!s@'V!s@0ZQ?c!s/$XQ>Y!~V3@!#F2'!/7C&!s7&p,5Hlast!#77~!#77J!+1G$!-3/+!,YN$?v!{y6!#`1E:!s]'!#76Uf0!tO,!#[F'G!#779>X!vj@!we&^Q?b!s/$[Q>]!we3!#JC&3{O2!s1%p,4Hlen!w]~!w]/=`!v{Q!#;A%\O2!w']Df0!#nu%!#;7%\!v~;[!v1>!v|&aQ?aQ6_Q1`Q>`!v|3c!#Mr%p+01J!{O~!{OPi!'-U,!wBW_!wB+S?w!wEZ!%/]$!wE&_O2S?x!#?Y8`!v`=!wG&dQ?`!s/$bQ>cQ:}!vwb!&zdJ4CQ4iQ!#B]'!u~P8cQ1DQ8[!#BI9!&za1!u^&gQ?_!#6~&f!#6~&S?y!sC'^Q!s2&iQ?]!sO'h!#7O/kQ?\!s@'j!s@0mQ?[!{+$CQ>l!{+3L!#wv0Q!~y~!~y0^!z]-!z$W=aO2Q!yo;C!uK@!v5&rQ?Z!s/$pQ>qQ!#<H&Q?sQ>oO4!v],vQ?Y!s/$tQ>u!sN1s!sN/zQ?X!s/$xQ>y!sN1w!sN/~Q?W!s/$|Q>}!sN1{!sN-?3Q?V!s/$1Q?2!sN0?0!sN/7Q?U!s/$5Q?6!sN14!sN/;Q?T!s/$9Q?:!sN18!sN/?Q?S!s/$=Q?>!sN1<!sN/CQ?R!s/$AQ?B!sN1@!sN/GQ?Q!s/$EQ?F!sN1D!sN/KQ?P!s/$IQ?J!sN1H!sN/OQ3u!s/$MQ?N!sN1L!sN'!#ir-!s$M!#U'-g02DjS?z!#jF%P!#jF5?{Q<tO2S?|O2Q1DQ?|!~R$!#bT+@Q1AQ?zQ?{Q<}O2S?}!sO&}!sO>~O2S?~!sO&~!sO==0O2S@!-Dw%@0Q>R!sO;1O2S@!#sw$Q@1Q>U!sO;2O2S@!#7a$Q@2Q1G!sO;3O2S@3!sO&3!#=H$!sO84O2S@4!sO&!#\H$!sO95O2S@5!sO&5!ul>9O2S@6!sO&6Q>e!sO;:O2S@7!sO&7!sO>;O2S@8!sO&8Q2^!sO;<O2S@9!sO&9!uC>=O2S@:!sO&:!sO=3<Q==O1S@!tQ$<!sW&<!sW@@;O1S@!t0$>!sW&>!sWA!t0$?O2S@@!sW&@!sWA?O1S@AO2S@B!sW&B!sWAAO1S@CO2S@D!sW&D!sWACO1S@EO2S@F!sW&F!sWAEO1S@GO2S@H!sW&H!sWAGO1S@IO2S@!+c?%@J!sWAIO1S@KO2S@L!sW&L!sWAKO1S@MO2S@N!sW&N!sWAMO1S@OO2S@P!sW&P!sWAOO1S@QO2S@R!sW&R!sW'!#uH-!s$MS@SeQ@Seg02EnQ?{Q2cQ>@Q2MQ2LO2S@TQ>C!s4%Q<tQ>KO4S@UQ2cQ!s@0}!s@&V!s@4~!s@&W!s@3=0Q>RO4S@X!s@41Q>UO4S@Y!s@42Q1GO4S@Z!s@43Q>\O4S@[!s@44Q>_O4S@\!s@45!tj&]!s@49Q>eO4S@^!s@4:!s@&_!s@4;Q2^O4S@`!s@4<!tP&a!s@4=!s@&b!s@3@;!s@&c!s@4!sZ'd!s@4?!s@&e!s@4A!s@&f!s@4C!s@&g!s@4E!s@&h!s@4G!s@&i!s@4I!s@&j!s@4K!s@&k!s@4M!s@&l!s@4O!s@&m!s@4Q!s@&nQ2oQ@TO1S@oO3!s$US@pO2S@qeS@rQ@qQ6_Q2L!}-,!#=s%Q3=f0O3S@s!}&&s!#;w%S@tpB112!/Ax$!s_7!#s;$!sd%u!sd&u!sd+!/XI$6S@w!sg<>!sb%x!sb&x!sb+y!sb'z!sb<?!sb%{!sb&{!sb+|!sb'}!sb<@!sb%!#?[%@~!sb'A!#H#$6SA1!sb;4Q!sb$A2!sb%A2!#<-%SA3!sb'4!#oZ$A5O2SA6O2SA7O2SA8O2!$&j$G7SA9g02HO!$?4&0O2Q@tepB0126Q6_Q@wQA8Q2LQ!sO$Io!sO0v!sO/zQA7!sO+K!sx1y!sO/}QA6!sO+L!sx1|!sO-A1QA5!sO+NM!sO/A0!sO/4!$9S$g02Okf0O1QA3!sE'!#Ee0!vj2g02QFSA:!#E@%R!#E@5A;!zU'A!#>d%A<!wk&!zR9A:QA;!zP0A=!s_&=!s_G!zH%A!#?H%A>!sZG!z@%A?!sZ&?!sZG!z8%A!#@#%A@!sZF!z0'A!sZ&!$#/$!sZ+!#;`0SABeQABeg02RK!w#&Q!w#5!#3z23!vC$!s=5!#~U%!sB8>!s=9?!s=9@!s=84QQ2^O4Q!#5712SACeSADQACQ6_g02STSAE!$:}+A;Q>Cg02T\SAFQ2BQ=7Q2rO4SAGO4SAHQ1?Q!sV4Q!sQ%<|!sQ&IO4SAJ!sQ@zQ=6Q5x!$f2$AKQ4!t,$LO4SAM!s_F|Q5xO3SAN!s_&OO4SAP!s_E1}Q5|O3SAQ!s_&RO4SAS!s_E3yQ1}O3SAT!s_&UO4SAV!s_E64Q3yO3SAW!s_&!};$Y!s_F7Q64O3SAZ!s_&[O4SA\!uZF~Q67O3SA]!s_&^O4SA_!s_FAQ1~O3SA`!s_&aO4SAb!#6r%cO2SAdO2SAeO2SAfO2SAgO2SAhO2SAiO2SAjO2!$d?0!$U,$@Q3!+3g$SAk!$QJ'6_Q>bQAk!#\3%:{Q:|!%fJ,ZO3SAl!#Ya-SAm!#`A~!#`A-DQ!%rA/An!#`DS@Q!'nT%aO!'k]IO4Q=XQ!$`a$!#4T&!$W/$A;!$`Y$Ao!$8c$ApO2SAq!t3&Ao!t3,SArO2eg02UbSAs!s_$7O2eQ2Bp-0g02VgSAt!xa&AGO3g02WDSA!$F\,A;g02XHSAv!sM-SAwO4Q!sw%AwO2!$zh,101eQAHeQ6_QAJQAjQ6_!u3&3;O2Q1@Q=P!tj$!x&b!$+7-!$O?BgQ!$fr+!x#O?j!u1&=W!#lW9!$+N+F!#cco!$']J!$jL$!'s4X?p!wT$U!zM:!$'>/F!#cl3!zR5<!~t$x!$gj%!zL'x!$hS%bO2O2e!yK&<|!zD+Q!z?,IO3Q!z:1Q!z5,IO3SAy!z5,y!z56J!z5%MQAiQ!$E~%!tq$5yO2QAkO!#Rk$@!#9]%2SAzQ1!/:\$2XeSA{!tI,5zQ4TO4Q4!{T$|!zl-!#3s\W!$'np4O6Q8aO7SA}!t#,!#j29XQAnO7!$%dI!$%R&!ub+8ZQ1?f3Q1@!$ZX'SA~!xp04z!%o=$B!$u4%=!'yC$!$%13!yt+!s+$If0Q3B!#81+!,+R%5SB!$k606_QAzQA|!$[/f7!-aK$!$`\CAz!$[#0g02YeSB2!y:-yQ4T!#:L%8YQ8]Q!#:>0Q8e!u#%g02[4g02[_SB3!#Co'4!%Gd%!-@1'~O2SB4Q8;!#C7%B3Q2Q!$&c$\9!s]+!sU'!,D+%!#~1&Q!,DB$8@O<!v>a?vQ4gQ57!v>CB4!v>'O!,:Q$nSB5Q1=Q1?Q!,M['80O2O2fLf1Q83Q8!}6$!,Kf'!,Jm%B6Q87Q7~Q81!sB-9!'{v$7~!'{vC}Q7!,,9&7}O2SB7!,Iv$Q!,G1,B6!'z~_8RQ!,>~,=!,>~-B8!xa-!'xdc!'jA,8!#mK2!#=r%!|u%9O2QA!+Y$%!#4t&Q!#4o-1UQB!%&e$\[SB:Q2SQ1a!sc$O1!#5-%!#77%!#6o1KO4!#7@4L!#7@>LO3SB;!#7@'B;!#7@5M!#7@$PQAh!#7@0!%sq%5y!#}p'!#7H$|!u_&<!uR65~!#7C,B=!#7C~!#7C+!#6dE!$;@A!,Hf%!$%y+!#76]!#6}5|O2SB>!vm%B0!#6}GQ!#6f4B<QB=!#6fgXQ4gQ7S!#3NC<!$jg1!#6a/}!#6a,xQ8z!#6a3}Q!#3|'!,=c'8m!#3|/o!sC$!,<+&!,;8%B?Q87Q8lQ8n!sB-!,;,&l!#3|HB7!,;,&!,:&+B?!#3q`uQ8vQ!#3\~!#3\8!yT$@!yT&9!}C-!}881UQB@O1Q!#3_$5x!sf$!#3_AN!#3_6O!#3_>OO3SBA!#3_+A!#3_5P!#3_$SQAg!#3_/!%zM&5}!#3_0!#UF$2SBB!uM661!#3_-C!#3_~!#3_N9C!|yBY!#3_~1}O2SBD!y1&>!#3_[BQBC!#3_g]Q4gQ7X!#3_CB!#3_=!'?N$!#3_$!&-E$!#3_19I!#3_+!,9z'99!#3_-9;!sC$!,8C&!,7O%BEQ87Q98Q9:!sB-!,7D&8!#3_K!,7D$!,6A,BE!#3__9AQ9B!#3_~!#3_8!yT%F!yT&@!#3_-B!#3_9F!#3_+|!sf$!#3_AQ!#3_6R!#3_>RO3SBG!#3_+G!#3_5S!#3_$VQAf!#3_0!#R:%60!#3_0!#aF$2SBH!#3_63!#3_-I!#3_~!#3_O^!|yB^!#3_~3yO2SB!&]F%BD!#3_[HQBI!#3_gbQ4gQ7]!#3_CH!#3_>2!#3_,_Q9a!#3_3d!#3_,!,69&9T!#3_/V!sC$!,4Z&!,3f%BKQ87Q9SQ9U!sB-!,3[&S!#3_LTQ9ZQ!,2X,BK!#3_`\Q9]!#3_~!#3_8!yT%L!yT&F!#3_-H!#3_9L!#3_'1}!sf$!#3_AT!#3_6U!#3_>UO3SBM!#3_+M!#3_5V!#3_$YQAe!#3_0!&/]%62!#3_0!#mF$2SBN!#3_66!#3_-O!#3_~!#3_O!%CmA!,7h%!#3_y64O2SBP!y1&J!#3_[NQBO!#3_ggQ4g!%8jEBN!#3_>5!#3_,zQ9|!#3_2:0!#3_,!,2P&9o!#3_/q!sC$!,0q&!,/}%BQQ87Q9nQ9p!sB-!,/r&n!#3_LoQ9uQ!,-o,BQ!#3_`wQ9x!#3_~!#3_8!yT%R!yT&L!#3_-N!#3_9R!#3_'3y!sf$!#3_AW!#3_6X!#3_>XO3SBS!#3_+S!#3_5Y!#3_$\QAd!#3_0!&69%65!#3_17!ub&T!#3_69!#3_-U!#3_~!#3_N:E!|yBh!#3_~67O2SBV!y1&P!#3_[TQBU!#3_glQ4gQ7g!#3_CT!#3_>8!#3_+!&B1$!#3_2K!#3_+!,-g':;!#3_-:!sC%!,,0&!,+<%BWQ87Q::Q:<!sB-!,+1&:!#3_K!,+1$!,'-,BW!#3__:CQ:D!#3_~!#3_9!yT$X!yT&R!#3_-T!#3_9X!#3_'64!sf$!#3_AZ!#3_6[!#3_>[O3SBY!#3_+Y!#3_5\!#3_$_QAc!#3_0!&<m%68!#YZ1~!ub&Z!#3_6;!#3_-[!#3_~!#3_O`!|yBm!#YZ~!#rZ$\!y1&V!#3_[ZQB[!#3_f57Q4gQ7l!#3_CZ!#3_>:!#3_,aQ:c!#3_3f!#3_,!,&~&:V!#3_/X!sC$!,%G&!,$S%B]Q87Q:UQ:W!sB-!,$H&U!#3_LVQ:\Q!,#E,B]!#3_`^Q:_!#YZ~!#YZ9!yT$^!yT&X!#3_-Z!#3_9^!#3_+!/Zw$!#3_A]!#3_6^!#3_>^O3SB_!#3_+_!#3_5_!#3_$bQ3u!$852!$88'6:!uF$SB`!uI%8E!uI8f0!#OC+~!%n`$1SBa!uK-!vc$l!#4o%>bQ!sw@6<!#4T-b!#4T~!#4TOzQ;0!#4&k!%sa&B\!#3wZ8EQBb!%^}j!$#\F8E!#3w=!'9^$AmQ;1!#3_,!,#=&:q!#3_/s!sC$!+}^&!+|u%BcQ87Q:pQ:r!sB,!+|j'p!#3_LqQ:vQ!+{g,Bc!#3_`xQ:y!#3_~4!$>l1?Q!$>N$B^!#3T,!}1:QApO1Q!|z0!#3G4`!#3G6a!#3G>aO3SBd!#3G+d!#3G5be!$p\9g02];!t#0!$b,$!t&$O2SBeQAGQ2cQBeQAI!s/'L!s/'O!s/'R!s/'U!s/'X!s/'[!s/'^!s/'aQ2oQBe!&8L8SBfO4SBgeSBhQBgg02^DSBip,2fxQ1eg02_PSBjQ=5Q2cQ2BQ2r!s/7oQ2!%YU'SB!1/D$7Q>AO1Q=fQ>AQ=>!01g$!s<&O1O3SBlQ>DQ@pQBfp+01SQ<TQ<U!$Pv/Q2?!&>t-g02``SBmQ<wQ2DO1SBn!v`$AQ<\!$3N$!s4,!/|q%1SBo!s<&=6!sE-?!sS0@!s4/4Q!s40R!s40S!s4,u!s/&><!t/'B!sA'wQ1FQ!%Y}$!sK';!sT3<\Q<b!t&/<c!s40d!s40e!sp6:!s/'=!&9h&!%Uy312Q2!%ZN2B!-O@$!sb61!s%1o!s]1q!s]-<\Q<jO1SBr!s7-k!u$0l!s40m!s40n!s40o!s40p!s40q!s40r!s40!&@h%!yg$3!s$aSBs!%c8$aiSBtg02boSBu!$P<%4TQBr!$Vy$BtQ!s=&~Q4T!tT$iO1!sB267!sB'h!sB54!sB'g!sB43y!sB'f!sB41}!sB']!sB45|!sB&4T!sB5x!u5$o!%d3$Bt!vI5SBvQ@!yj$@TQ!$n{'!$nj'!$nY'!$nH'!$n7'!$m~'!$mm'!$m\'!$mK'!$m:'!$m%'!$lp'!$l_'!$lN'!$l='!$l+'!$ks'!$kb'!$kQ'!$k@'!$k/'!$jv'!$je'!$jT'!$jC'@n!s/&!$]P/_!$]P=_!$]P8_!$]P8_!$]P8_!$]P7!s=8R!s=9S!s=9T!s=8<]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=%!$rOX!s$cSBwQ2cQAFQ=7!s/&<|!s/&AK!s/'N!s/'Q!s/'T!s/'W!s/'Z!s/']!s/'`Q2oQAF!#4o6x!s,%yQ2!#B,&AFO2SBzQ!$a1$!tU%=7O!#5[$z!#?e${QBx!sX&!s%&AQ2LO2SB|Q2MO2SB}Q>AO2SB~Q>CQ!s4$!s/$|Q2MQ>C!sV%!&MM$O4Q3@O4Q=!%st%B~!t2$C0O9SC1Q=zQ3oQ>@g02d5SC2Q42!%|u$2SC3Q>CQ!s9,Q!sU$O4SC4O2Q1MQC3g02e>SC5Q1eQ!#Bj$4GQBkQBlg02f?Q2?!#B#%5H!t_$TO2QBfO5SC6Q!%~-&8QC4O3dQ4Hg02gKSC7Q16f0O1Q16f1O!%|N'6f2O1f1f0!&7B&Q3Pf3f2O2!s/%1O2O3SC8!#NM$!sI,2f1!sI%2!&8#+16f3O1!sA$!&Yu%SC9QC8!sB&4O1!t$$!sB&g02gi!1SF%3f0!&iZ'0012!s-%0i2o2!/n/%oi2p2!/n-%p!s+$HSC:Q!uM4C9pB112o!s+$p!s+$HSC;f0Q1<Q2@Q1UQ2?O1SC<!,J-&?!w=%!uM$!sK%!uO$Q1<QC<O2O3d!$P%%gSC=f4f3!u&&!116,1?g02hMSC>!$pO%T!$tP5C?g02iRSC@QC1O1SCA!w;%?!&e60g02jVSCBg02k^Q>Dg02lfO2SCCQC!&F0$2rO3SCDQ!&bE'!-a9$CE!&%+%V!w{'F!#SJ,3!ts%miSCG!#KX+C?QC1O4!&`K4T!&`K0SCH!&`N'!&#f&!uF$nmSCI!uF&JO2O1g02ooSCKQC?!sf%g0316SCL!sK&MO3!&`p%O2!#X^'5O!1;M,1?Q!vf+U!vf7NQ!vY0!v$+CEQ<DO3SCO!un2Q!ui0N!ui:U!ui3P!ui5NQ!u\%QCKQCN!sx'!uJ9!&dUI!1D/1SCQ!&dX-E!1]x&CR!&dB6!1DIOp+01Y!yA%SO!&dN;SCTO!&dQ40!w`3W!w`7U!w`=CSO3SCV!w`@U!w`/!u~-!wE+U!wE/U!wE;!tv0X!tv7WQCAf1!tv52tQ<GO3SCX!tv@W!yX:X!x93Y!x9-!u9&W!u9/W!u99!yPJ!1HR1SCZQ!y<9[!y<S]!y<%[!y<?\!y<8!w>+Z!w>7]QCAf3!w>51Nf6f1O2QC[O3SC^!wD?!t,%[!t,7_!yV0Z!wC+!&4T&C_!wC/_!wC:!tj2!&sv'^!#6U&`!tmE\!tm7a!yM:\!x63b!u0+5!u0'a!u0/a!u07!yKJ!1Lp1SCc!yK:_!yKS!1LyASCd!yH8!w2/!/vX'`!w2'e!w2E_!w27f!xy0c!vo+8!vo'f!vo/f!vo8!t<8`!t<7g!xH:`!w33h!tW+9!tW'g!tW/g!tW5!xFJ!1P11SCi!xF:c!xFS!1P:ASCj!~h9!vY4b!vY7k!wo0i!v>+<Q!&A:-c!sa7l!vX/l!vX7!vC3d!vC3m!t>+=Q1U!#bB$Cn!',SVd!0'CCd!0'CCd!0'CCd!0'CCd!0'CCd!0'CCd!0//1=XO1SCo!sP8!0'K,Cp!w?&SCq!#nQ'!xG&!w/2!xG+d!xG7rQBn!xG+r!w<&BvO3SCs!xJ<e!xJ3t!tA+>Q!xBYe!xBDe!xBDe!xBDe!xBDe!xBDe!xBDe!xB-SCuQ!x=8e!x=+SC!w5$w!w5&!~[%ef0O1QCqQ7yQ2LQ=XQ2L!wO5f!wO3x!wO+?!wOZf!wODf!wODf!wODf!wODf!wODf!wODf!|k1!vq$!sL7!|g/y!wM+012lf0Q2T!#u{$!|l&!{Q5CuQ6<Q!x3%z!|B'C:Q!#Rh'EQCn!#R`&D!#R`2E!#R`+nO!#R`-!#C6&!'=+$D!'=+,D!'=+$Cn!0:`$1=QCnQ!'=j6h!'259Af0!y1Wh!y1Dh!y1Dh!y1Dh!y1Dh!y1Dh!y1Dh!0;;Ch!y,0{!y,/7SC|!#P@%!y/+!w=-g!}L3}!w@+@Q2E!wAWg!wADg!wADg!wADg!wADg!wADg!wADg!wADg!wA0~!wA&fOfAQC{!#TW$3oQ2:QC{O2SD0Q!'Jo8AO4SD!&]4/fA!uX$SD!'Ju1D3!sI0_O2SD4!&^Z1D5!&Da%!sO-eO2SD6!&_O,SD7!t>3gO2SD8!&^>1D9!sM3kO2SD:Q1U!''D&BpO2O1SD;O3SD<!sU3nO2SD=!sU/q!sU%>O3SD!sR1dO2SD@Q6<O3SDAO2SDBO2SDCO2g0329SDDQ1=Q!u>$!#>l+h!#>l5DEg032WSDFQBs!z-'1!uu+f=Q2e!%3/$1=!v3,2SDGO6QD7Q!1WN+1S!1WM2!v`'!|o%QDG!u9'!sT+!sI+eQ1NfB!tN$f0O6i2q1!$/H$qQ6_QD9QDCQ!uJ&!#KJ&DEQ!u'&g!u'-!wV&f=Q2g!u-0!wo'2SDHO6QD9!u1-!sB&!u43!xJ+!u7'H!u7-!sZ+!sO/!u='g!u=%!u8-<QDB!u8':!u84!|m%1QD;f=Q2k!u/+D;O2SDIO6QD<!t~&D;!tu/D;!tl,I!tl&D;!s=$!tZ'k!tZ4?QDA!tZ'=!tZ4n!tZ'>f=Q2n!tZ,>O2SDJO6QD?!tZ'>!tZ0>!tZ,J!tZ'>!s=$!tZ'n!tZ0!tQ&@!tQ4d!tQ&6<f=Q2d!tQ+6<O2SDKO6QDA!tQ&6<!tQ/6<!tQ,!'I[&6<!s=$!tQ'd!tQ/!$30&QD1e!v9$3QD5!tf'2!tf4\!z#-!#3o$!'Xx$!y~/!#4/%2SDLO6QD3!y}-!sA%Q!y|2!#4`&!u-'L!y{-!sX'!sM-!u>'\!vi74!u%4_!|&/!#5O$f=Q2_!|&1!#5h%2SDMO6QD5!|&/!sB%!u+3!#6C'!u,'M!|&/!sZ'!sO/!u/'_!wG3SDN!#SA$f;f1g033[f1Q2qQ2qQ4Hf0O5O2i2r2H!'X}$!s+%3SDOO!/Sj$Q!#B:$!s2%i2s4__r!&sf$!'%A$Qi2t4Hinv!s4$t!'Z?&1!'Z?3!sF$!'Yd$i!sLCi2u2H!/aw$u!sxH5!'[_6126000i2v1e!u#$vi2w4Hso!'hr$wi2x3Hfb!s3$xi2y3Hv!s3%yi2z5Hpins!s5$zi2{4Hsc!$AK${i2|3Hs!uy%|i2}2C!0aX$}f0O1Q<!'>k,!'Gs+!&ta&!&ts'!'E6-4GQ!'E1+Q=CO4SDP!#v%'3SDQO3SDRO3SDSO3SDTQ!'D'1DSQ!'@21DRQ!'7m1DQQ!',q-!t/,!',q7@Q=iQ1A!$IG'!sJ8f0!%X%$DU!sL&!$Q=$!$I/W!$F7@!&HO$!-kA'DV!$I:'DV!$HtBQ2LQDU!%M-%AO!%SK/Q!'-12kQ!'$_$pQ!&{y$@Q=r!s\$e!s2$sQ=J!&{c5DPO4eQ!&{V-Q!&{Q:DTO3O4SDWeQDWQ!&{L$!&{;'DPQ=yO3SDX!&z_6DXO4SDYeQDYQ!&rE$!%tu$!%g=$BhQBgQ!$@z+Q!$@u@4G!$@u1DZQ!$@PTQ!$@K%FO1SD[QBsQ!$6|$BwQByQ!$$a$C0O9SD\QDXQ3oQ!$#F3!s@$O4SD]!$#F&Q!$#A1!th%!#~{/D]!#~{$Q!#{9<QC>QC?QC@QD\O1SD^!#zm7QCBQCCQD!&1i$2rO3SD_Q!#z93!#po0?QD\!#aK+!#yq6QCI!tE&`!#[p'!#yg%QCL!sA&a!#ybICNQ!u40D_Q!#y:C!to/!#xw7!tg-!#xw&!t_:!#f`>!#x\0G!#x\&DbO3Q!#wOBCU!uM5!#w#B!uM/!#w#7!uM-U!uM;!tN'WQD^!#ve,D_Q!#vWC!tN/!#v<7!tN-W!tN9!vm@ZQ!vY%!#tl;C]QD^!#tR,D_Q!#t>@C_!u'0!#s|7!u'-_!u':!t<,!#se?Ca!t<0!#s07!t<-a!t<7!v?@c!v?&!#qc;D_Q!#qL@Cf!tq0!#q27!tq-f!tq8!sz3g!sz0!#pU7!sz-g!sz5!uk@i!uk&!#o0DCk!tW0!#nn4Cl!tW/l!tW7!sa%!#n92FO1SDcQ!#jc+Dd!#jcDCrQD[!t<%!#j81!#aJ/DcQ!#fI7Dd!#fI5!#f-/DcQ!#b\ODcQ!#bN8GQDc!#bN&F!#bN2G!#bN'DcO!#bN<F!#bN,F!#bN$Dc!#bN'DcQ!#^@$G!#^@,!#]}0GQ!#ZW4Gf0QD0QDNQ!#H_8!s+$!#HW%!s+$!#HOi!s+$!#HIc!tl$v!s+$!+,u$!/uP$y!s+$z!s+${!s+$|!sp$}f0O1n2002127!sq%2!sz$!s'$i2~2b!sy%~!s+$7i303FINpB2130i314BRfr!s4$1i323P2'!s3$2i336USTRM8!s6$3i34!s6%1!s6$4i355UWIN!s5%5i364UP!$e_$36i373US!s3%7i383US!sm%8i393U22!s3$9i3:3U2!sM%:i3;3U2!tz$3;i3<3U19!s3$<i3=3U1!sg%=i3>2U!s?%>i3?2U!s>%?i3@2U!sq%@i3A2MF!s2$Ai3B3HfPpB013Bi3C3HfS!s3$C!+&#<!wo%i3D3Hmf!sS$D!sSEE3HF!sS%E!sSEF4Hsp!s4$3F!sT?2!sT$G4C196!uF$Gi3H3_H!}p$3Hi3I2M!uR%I!yh7!tC1J2M!uq%J!sREK3_H2!sS$K!sSEL3_H1!sS$L!sSEM3_H!up%M!sSEN2_H!sR$N!sRC!s+$|!}3?212!uH%Ni3O2HD!s2$O!tREP4HPB'!sT$P!sTEQ3HS!sS%Q!sS=i3R3HL!|x%Ri3S5HPB!s5&Si3T2HB!s2$Ti3U5Hbufp!sw$Ui3V2P!w/%Vi3W2P!uF%Wi3X3P1!y&%Xi3Y3P1!s@%Yi3Z3P1!sY%Zi3[3P1!wB%[i3\4Hlev!s4$\i3]4regs!s4$]o").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma epi_blk : forall regs (regs0 : bvmap 5 word) m1 m X,
  FI m1 m X -> FRAME m regs0 -> KRW regs ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0xa1c)) : word) m s6u_rom) (mkst R ra m s6u_rom)
    /\ getr R 2 = zw sp /\ getr R 1 = ra
    /\ (forall r : reg, reg_in r [8; 9; 18; 19; 20; 21; 22]%bv = true -> getr R r = getr regs0 r)
    /\ (forall r : reg, reg_in r [1; 2; 8; 9; 18; 19; 20; 21; 22]%bv = false -> getr R r = getr regs r).
Proof using HLb HPBL Hlast Hret Hsp.
  intros regs regs0 m1 m X HF (C1 & C8 & C9 & C18 & C19 & C20 & C21 & C22) HK. open_fi HF. kdw HK.
  pose proof Hret as Hret'.
  pose proof (u64_range ra) as U1. pose proof (u64_range (getr regs0 8)) as U8. pose proof (u64_range (getr regs0 9)) as U9.
  pose proof (u64_range (getr regs0 18)) as U18. pose proof (u64_range (getr regs0 19)) as U19. pose proof (u64_range (getr regs0 20)) as U20.
  pose proof (u64_range (getr regs0 21)) as U21. pose proof (u64_range (getr regs0 22)) as U22.
  run_open pC 20%nat NoDirs
      [RVal (EVar 50); RVal (EVar 51); RVal (EVar 52); RVal (EVar 53); RVal (EVar 54); RVal (EVar 55); RVal (EVar 56); RVal (EVar 57)]
      KPW
      [S; PB; 0; 0; 0; last; 0; 0; SP; 0; 0; 0; 0; 0; 0; 0; 0; 0;
       bv_unsigned ra; bv_unsigned (getr regs0 8); bv_unsigned (getr regs0 9); bv_unsigned (getr regs0 18);
       bv_unsigned (getr regs0 19); bv_unsigned (getr regs0 20); bv_unsigned (getr regs0 21); bv_unsigned (getr regs0 22)] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  exists R. split; [exact Hms|].
  split; [reg1 HR Hfr|]. split; [reg1 HR Hfr|].
  split; [| fr_weak Hfr].
  intros r Hr. apply FillWin6uD.reg_in_true_In in Hr. cbn [In] in Hr.
  destruct Hr as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]; reg1 HR Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma wind_pre : forall regs (regs0 : bvmap 5 word) m1 m X,
  FI m1 m X -> FRAME m regs0 -> KRW regs ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x358)) : word) m s6u_rom) (mkst R ((waddr! AddrU.f_bi_windup) : word) m s6u_rom)
    /\ getr R 10 = zw S /\ getr R 2 = zw sp /\ getr R 1 = ra
    /\ (forall r : reg, reg_in r [8; 9; 18; 19; 20; 21; 22]%bv = true -> getr R r = getr regs0 r)
    /\ (forall r : reg, reg_in r [1; 2; 8; 9; 10; 18; 19; 20; 21; 22]%bv = false -> getr R r = getr regs r).
Proof using HLb HPBL Hlast Hret Hsp.
  intros regs regs0 m1 m X HF (C1 & C8 & C9 & C18 & C19 & C20 & C21 & C22) HK. open_fi HF. kdw HK.
  pose proof Hret as Hret'.
  pose proof (u64_range ra) as U1. pose proof (u64_range (getr regs0 8)) as U8. pose proof (u64_range (getr regs0 9)) as U9.
  pose proof (u64_range (getr regs0 18)) as U18. pose proof (u64_range (getr regs0 19)) as U19. pose proof (u64_range (getr regs0 20)) as U20.
  pose proof (u64_range (getr regs0 21)) as U21. pose proof (u64_range (getr regs0 22)) as U22.
  run_open pC 20%nat NoDirs
      [RVal (EVar 50); RVal (EVar 51); RVal (EVar 52); RVal (EVar 53); RVal (EVar 54); RVal (EVar 55); RVal (EVar 56); RVal (EVar 57)]
      KPW
      [S; PB; 0; 0; 0; last; 0; 0; SP; 0; 0; 0; 0; 0; 0; 0; 0; 0;
       bv_unsigned ra; bv_unsigned (getr regs0 8); bv_unsigned (getr regs0 9); bv_unsigned (getr regs0 18);
       bv_unsigned (getr regs0 19); bv_unsigned (getr regs0 20); bv_unsigned (getr regs0 21); bv_unsigned (getr regs0 22)] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  exists R. split; [exact Hms|].
  split; [reg1 HR Hfr|]. split; [reg1 HR Hfr|]. split; [reg1 HR Hfr|].
  split; [| fr_weak Hfr].
  intros r Hr. apply FillWin6uD.reg_in_true_In in Hr. cbn [In] in Hr.
  destruct Hr as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]; reg1 HR Hfr.
Qed.

(* [comment removed for export] *)
Definition Fbw : franges := [(S + 40, 8); (S + 5936, 2); (S + 5940, 4); (PB, PBL); (S + 5944, 4)].
(* 1.4 (      ): (S + 5944, 4) = bi_used, stored by bi_windup; kept last so BRH_bw's four positions are unchanged *)

Lemma Fbw_bu : sub_franges Fbw (S + 5944) 4.
Proof using .
  unfold Fbw. apply sub_franges_later. apply sub_franges_later. apply sub_franges_later. apply sub_franges_later.
  apply sub_franges_here; lia.
Qed.

Lemma BRH_bw : BRH Fbw S p PBL.
Proof using HLb.
  pose proof HLb as (H1 & H2 & H3 & _ & _ & _ & _). unfold BRH, Fbw.
  split; [exact H1|]. split; [exact H2|]. split; [exact H3|].
  split; [apply sub_franges_here; lia|].
  split; [apply sub_franges_later; apply sub_franges_here; lia|].
  split; [apply sub_franges_later; apply sub_franges_later; apply sub_franges_here; lia|].
  apply sub_franges_later. apply sub_franges_later. apply sub_franges_later. apply sub_franges_here; lia.
Qed.

Lemma Fbw_GFB : forall x, in_franges Fbw x -> in_franges GFB x.
Proof using HLb.
  pose proof HLb as ((HS1 & HS2) & _). unfold Fbw, TFB6u_1.GFB, dsl_SIZE.
  intros x [Hx|[Hx|[Hx|[Hx|[Hx|[]]]]]]; cbn in Hx |- *; lia.
Qed.

Lemma Fbw_sub : forall x, in_franges Fbw x -> in_franges F x.
Proof using HFS HLb.
  pose proof HLb as (_ & _ & _ & H40 & H36 & H44 & HP). unfold Fbw.
  intros x [Hx|[Hx|[Hx|[Hx|[Hx|[]]]]]]; cbn in Hx.
  - apply H40. lia.
  - apply H36. lia.
  - apply H44. lia.
  - apply HP. exact Hx.
  - apply HFS. unfold dsl_SIZE. lia.
Qed.

Lemma wind_blk : forall regs (regs0 : bvmap 5 word) m1 m X,
  FI m1 m X -> FRAME m regs0 -> KRW regs -> BINV PBL X -> ds_pending (bi_windup X) <= PBL ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x358)) : word) m s6u_rom) (mkst R ra m' s6u_rom)
    /\ FI m1 m' (bi_windup X)
    /\ getr R 2 = zw sp /\ getr R 1 = ra
    /\ (forall r : reg, reg_in r [8; 9; 18; 19; 20; 21; 22]%bv = true -> getr R r = getr regs0 r)
    /\ (forall r : reg, reg_in r [1; 2; 8; 9; 10; 11; 12; 13; 14; 15; 16; 18; 19; 20; 21; 22]%bv = false -> getr R r = getr regs r).
Proof using HFS HLb HPBL HUB Hlast Hret Hsp.
  intros regs regs0 m1 m X HF HFR HK HBI Hroom.
  destruct (wind_pre regs regs0 m1 m X HF HFR HK) as (R1 & Hms1 & Q10 & Q2 & Q1 & Hsv & Hfr1).
  pose proof HF as (HB & HRC & HAG & MF & HGR).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & _ & MS & MP & _).
  pose proof (bi_windup_run6u_ok Fbw m m S p PBL X ra R1 BRH_bw Fbw_bu Hret (BR_self F Fbw mem0 S p PBL m X HB) HBI Hroom HUB Q10 Q1)
    as (R & m' & Hms & HB' & Hfr).
  unfold A6U_BI_WINDUP' in Hms. replace (zw AddrU.f_bi_windup) with ((waddr! AddrU.f_bi_windup) : word) in Hms by (apply bv_eq; reflexivity).
  destruct (BR_back F Fbw mem0 S p PBL m m' X _ HB HB' Fbw_sub) as [HB2 Hag].
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB') as (_ & _ & _ & _ & _ & MS' & MP' & HGR').
  exists R, m'. split; [eapply msteps_trans; [exact Hms1 | exact Hms]|].
  split.
  { split; [exact HB2|]. split.
    { apply (trees_rod_clear_agree R6u _ m m' HRC Hag).
      unfold Fbw. pose proof HLb as ((HS1 & HS2) & _). unfold dsl_SIZE in HS2.
      intros x [Hx|[Hx|[Hx|[Hx|[Hx|[]]]]]]; cbn in Hx;
        [apply MS; unfold dsl_SIZE; lia | apply MS; unfold dsl_SIZE; lia | apply MS; unfold dsl_SIZE; lia | apply MP; exact Hx
        | apply MS; unfold dsl_SIZE; lia]. }
    split.
    { eapply agree_out_trans; [exact HAG|]. eapply agree_out_weaken; [exact Hag|]. exact Fbw_GFB. }
    split; [intros x Hx; apply HGR'; apply MF; exact Hx|].
    intros x Hx. apply HGR'. apply HGR. exact Hx. }
  split; [rewrite (Hfr 2%bv eq_refl); exact Q2|].
  split; [rewrite (Hfr 1%bv eq_refl); exact Q1|].
  split.
  { intros r Hr. apply FillWin6uD.reg_in_true_In in Hr. cbn [In] in Hr.
    destruct Hr as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];
      (lazymatch goal with |- getr _ ?r = _ => rewrite (Hfr r eq_refl) end; apply Hsv; reflexivity). }
  intros r Hr. rewrite (Hfr r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  apply Hfr1. eapply reg_in_sub; [|exact Hr]; reflexivity.
Qed.
End Walk.
End FXG.
