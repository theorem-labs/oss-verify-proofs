                                                  
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 BitsLib TrSmallModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u DS6u TreesRod6u TreesApi6u TrApi6u CompressBlk6u_1 SendTree6u_1 SendTree6u_2 SendTree6u_3 SendTree6u_4.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_SendTree6u_5 () := KReplay.lz_vm "#$,FI47Corelib4Init9Datatypes3nat00C!sE;7nat_ind!sf,7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2leK!s`?1!s`<3sub!sC=add!s~@2!sD=8positive03!t-<6of_natC4ELinuxProcessSemantics5Riscv7Prelude5bvmap!t]>N!t]I1!sKG2I45stdpp9bitvector;definitions2bv00!xZ<6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t4[4D17b3D6U<SendTree6u_12CI!sxr5HREGSC<!s{o53FXG4Walk3BND!wQ25Logic2eq!v;^!wI@3Len!uF{2OK!vI|FINK!{?D!|/-!vl-4True01!ul|SLK!#6:?1C!td79False_indC4!#3k%9micromega;ZifyClasses7rew_iff!sMB5mkrel!t988iff_reflK!z';1!t'Eapp!#5d;>pow_pos_nonneg!#8;=t!#7X<powI!x,=!#98<:pow!tG&!wN<4list01I!u\5:ZM!ug,!t#$!y1$!#5z=!sr%0K!sr56VarMap1t03!sD@1!sD@2I!sD?!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eK!#=l/!u|3uni!t\?4kind!u`8!t|34K!t|L!su77EnvRing5PExpr!st8!sI23!sIE2!sIE1!u,D3Op203K!v`A1K!#<zB2!vbF3!x5<8B!sJ&!sH6!{b-CZ!sT$Checker_sou!xj?bool00K!sFA1!t@A=!t@0C!{Z<4f!zE5!~w%5False!tV>3na!|]$!sb63and!#<Qm9TreeModel5tsize!#9bz9BND_facts!#>v8or!#Hx3!uf&not!#G6?3!x\=prod!x\?!sF$!#<M{4cnts!t'{7L!vl%!#9S24Znat5Nat2Z8inj_succ!sJ>9i!#;A&!}bF5!uC|OK_step!#Ni;4and!#MI=lt!sC>eqb!|<l5Trees;tree_counts!}?mSend!}?$6sbs_ok!t$v8st_call!u+w7sbs_run!#CN8eq_ind_r!sD86!sD%!#Lpq8PURE_!#JS}7CI_PUREC!#IT?4BvWf!um27Sumbool?s!s-%_of_bool!#4x16Specif7!sL&!#:VC2!|N<9andb_pro!#G0<6ltb_!#Fd=6eqb_eq!wkr6h_cont!#4'E6!#@DH1!#GpA!#?z6!#Gp:2!tAD5Psatz!tjF!sO&!#Cj>3Pol!#BzE!sp&!u>O!#FJF7!v}I5!#UL9x00I8!y0Z6CatSim6msteps!#YRf6Segs6u8s6u_segsC!ti[8PropExec4mkst!tgl7s6u_rom!#[:rJREGSC9!s{Z2E19SymEx2Tac6reg_in!tpsCLOBI!wUfgetr!#7~z8FIN!#?u$!t/z5latchK!#IT;!#KF+4Bool!s'$>andb_f!#Yp$ff!#7m@ge!sF<7eqb_n!#7nvemit!yEsD!#cK~@cnts_!#CR-!wX75proj1!#Agk6ZIface7arr_get!#dYx=ds_bl!uQ%fc!t2~!t2&dl!xgr3TGT!wT,5Lists7ListDef6repea!#@7=to!#oG$!#>F:negb!sD<3app!#GDu3bl!wNz7REP_3_6!#M4=eb!tIy9REPZ_3_1!#l`y;!t-$11_138!#3`rGREGS!s{r!#K8$blc!wR<8ltb_spec!#WZ;8BoolSpec!#sjr27rep_arm!tk=eq!tkB7reflect00!#;a{z!tq$!upp35e!s{u16tz_blk!vJ<:comparison!#Nw=!sL/2!#R{;sy!u4s7tn!u5$!#5^<fs!#=dr6cntsnz!tA=snd!#@F@sy!z|Brefl!#UE{SL_step".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 (               ),               *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp : Z).
Variables (t : tree_id) (mc : Z).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation T := (S + toff t).
Local Abbreviation SP := (sp - 112).
Local Abbreviation BRm := (BR6u F mem0 S p PBL).
(* [comment removed for export] *)
Local Abbreviation L i := (Len ds t i).
Local Abbreviation BC c := (arr_get (ds_bl_tree_fc ds) c).
Local Abbreviation BL c := (arr_get (ds_bl_tree_dl ds) c).

Hypothesis HH : STH F mem0 mem S p PBL ds ra sp t mc.

Let Hret : ret_ok ra := sth_ret _ _ _ _ _ _ _ _ _ _ _ HH.
Let HLb : BRH F S p PBL := sth_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hfr112 : call_frame F mem S PB PBL sp 112 := sth_fr _ _ _ _ _ _ _ _ _ _ _ HH.
Let HBR0 : BRm mem ds := sth_br _ _ _ _ _ _ _ _ _ _ _ HH.
Let Ht : t = TL \/ t = TD := sth_t _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hmc : 0 <= mc /\ mc + 1 < tsize t := sth_mc _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hlen : forall i, 0 <= i <= mc -> 0 <= Len ds t i <= 15 := sth_len _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hdl : forall i, 0 <= i < tsize t -> 0 <= arr_get (tree_dl ds t) i < 65536 := sth_dl _ _ _ _ _ _ _ _ _ _ _ HH.
Let HbC : forall c, 0 <= c < 19 -> 0 <= arr_get (ds_bl_tree_fc ds) c < 2 ^ 15 := sth_bc _ _ _ _ _ _ _ _ _ _ _ HH.
Let HbL : forall c, 0 <= c < 19 -> 0 <= arr_get (ds_bl_tree_dl ds) c < 16 := sth_bl _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hbinv : BINV PBL ds := sth_binv _ _ _ _ _ _ _ _ _ _ _ HH.
Let HPBL : 0 < PBL := sth_pbl _ _ _ _ _ _ _ _ _ _ _ HH.
Let HUB : UBT S p := sth_ub _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hsp : 112 <= sp <= 2 ^ 63 := proj1 Hfr112.
Let Htt : 212 <= toff t /\ toff t + 4 * tsize t <= 2904 /\ 1 <= tsize t <= 573 := toff_tsize t.
(* [comment removed for export] *)
Local Abbreviation PURE := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.PURE PBL ds).
Local Abbreviation GI := (SendTree6u_1.GI S p PBL).
Local Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.CI F mem0 S p PBL ds).
Local Abbreviation PURE_send := (SendTree6u_1.PURE_send PBL ds).
Local Abbreviation PURE_Len := (SendTree6u_1.PURE_Len PBL ds t).
Local Abbreviation PURE_blc := (SendTree6u_1.PURE_blc PBL ds).
Local Abbreviation KREGS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.KREGS S sp t mc).
Local Abbreviation HREGS := (SendTree6u_1.HREGS S sp t mc).
Local Abbreviation DREGS := (SendTree6u_1.DREGS S sp t mc).
Local Abbreviation GREGS := (SendTree6u_1.GREGS S sp t mc).
Local Abbreviation JREGS := (SendTree6u_1.JREGS S sp t mc).
Local Abbreviation FRAME := (SendTree6u_1.FRAME sp).
Local Abbreviation cnts0 := (SendTree6u_1.cnts0 ds t).
Local Abbreviation SNEXT := (SendTree6u_1.SNEXT mc).
Local Abbreviation Htt2 := (SendTree6u_1.Htt2 F mem0 mem S p PBL ds ra sp t mc HH).
Local Abbreviation HT2 := (SendTree6u_1.HT2 F mem0 mem S p PBL ds ra sp t mc HH).
Local Abbreviation cntsnz := SendTree6u_1.cntsnz.
Local Abbreviation XZREGS := (SendTree6u_4.XZREGS S sp t mc).
Local Abbreviation XZP := SendTree6u_4.XZP.
Local Abbreviation XZ10 := SendTree6u_4.XZ10.
Local Abbreviation XZ138 := SendTree6u_4.XZ138.
Local Abbreviation z10a := (SendTree6u_4.z10a F mem0 mem S p PBL ds ra sp t mc HH).
Local Abbreviation z138a := (SendTree6u_4.z138a F mem0 mem S p PBL ds ra sp t mc HH).
Local Ltac xzregs H := destruct H as (HK & P23 & P14 & P15 & HRB & P25 & P24 & P8).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac nf := cbn [SendTree6u_1.stF].

(* [comment removed for export] *)
Local Ltac st_read :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = pb ?tt ?i =>
      match goal with H : cells sg m ?P 4 2%nat ?len (arr_get tt) |- _ =>
        eapply (pb_read4m sg m P len tt i a H); [lia | lia] end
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
            | nf; st_read
            | change (2 ^ 3) with 8 in *; change (2 ^ 1) with 2 in *; zcond_close
            | nf; match goal with H : zaluw ALU_SRL _ _ = 0 |- _ => rewrite !H end; zcond_close
            | nf; apply srl_check0u; lia
            | nf; symex_read_auto
            | nf; symex_store_auto
            | nf; symex_sok_auto
            | intros; nf; apply pb_range ].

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
               | _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StepTac.vm_eval (bv_unsigned pcw) end in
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
Local Ltac ob_fbq := intros; nf; apply pb_range.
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
Local Ltac run_with vb fuel dirs rds pins pv :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in vb in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs stC fuel dirs rdv pinsv vbv NoRegions pv NoVals (SendTree6u_1.stF ds t) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run_with_open vb fuel dirs rds pins pv :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in vb in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs stC fuel dirs rdv pinsv vbv NoRegions pv NoVals (SendTree6u_1.stF ds t) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.
Local Ltac run fuel dirs rds pins pv := run_with VB fuel dirs rds pins pv.
Local Ltac run_open fuel dirs rds pins pv := run_with_open VB fuel dirs rds pins pv.
Local Ltac run_dbg fuel dirs rds pins pv :=
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_dbg s6u_segs stC fuel dirs rdv pinsv vbv NoRegions pv (mkst regs pc m s6u_rom)
  end.

(* [comment removed for export] *)
Local Ltac open_br HB HP :=
  let P1 := fresh "Pbinv" in let P2 := fresh "Pfc" in let P3 := fresh "Pdl" in let P4 := fresh "Plen" in let P5 := fresh "Plens" in
  pose proof HP as HP'; destruct HP' as (P1 & P2 & P3 & P4 & P5);
  let Hbv := fresh "Hbv" in let Hbb := fresh "Hbb" in let Hpd := fresh "Hpd" in
  pose proof P1 as HBI'; destruct HBI' as (Hbv & Hbb & Hpd);
  let HS' := fresh "HS'" in let HPB' := fresh "HPB'" in let HD := fresh "HD" in
  pose proof HLb as HL'; destruct HL' as (HS' & HPB' & HD & _); unfold dsl_SIZE in HS', HD;
  let MS := fresh "MS" in let MP := fresh "MP" in let Hsc := fresh "Hsc" in let Har := fresh "Har" in
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & _ & _ & MS & MP & _); unfold mapped, dsl_SIZE in MS, MP;
  let C40 := fresh "C40" in let C16 := fresh "C16" in let C5936 := fresh "C5936" in let C5940 := fresh "C5940" in
  let Cpb := fresh "Cpb" in
  destruct (BR_cells _ _ _ _ _ _ _ _ _ _ _ HB) as (C40 & C16 & C5936 & C5940 & Cpb); dsred in C40; dsred in C5940; dsred in C5936; dsred in Cpb;
  let TDl := fresh "TDl" in let BLc := fresh "BLc" in let BLd := fresh "BLd" in
  pose proof (arrays_dl s6u_segs _ _ _ t Har) as TDl; pose proof (arrays_fc s6u_segs _ _ _ TB Har) as BLc;
  pose proof (arrays_dl s6u_segs _ _ _ TB Har) as BLd; cbn [toff tsize] in BLc, BLd;
  (* [comment removed for export] *)
  rewrite ?tree_dl_set_bi_buf in TDl; rewrite ?tree_fc_set_bi_buf in BLc; rewrite ?tree_dl_set_bi_buf in BLd;
  try rewrite (P3 t) in TDl; try rewrite (P2 TB) in BLc; try rewrite (P3 TB) in BLd;
  cbn [tree_fc tree_dl] in BLc, BLd;
  replace (S + 2748 + 2) with (S + 2750) in BLd by lia;
  clear Hsc Har;
  let Hsp' := fresh "Hsp'" in pose proof Hsp as Hsp';
  let Htt' := fresh "Htt'" in pose proof Htt as Htt';
  let Hmc' := fresh "Hmc'" in pose proof Hmc as Hmc';
  let HfS := fresh "HfS" in let HfP := fresh "HfP" in
  pose proof Hfr112 as Hcf'; destruct Hcf' as (_ & _ & _ & HfS & HfP); unfold dsl_SIZE in HfS, HfP;
  pose proof Htt2 as Htt2'; open_ubt HUB.

(* [comment removed for export] *)
Local Ltac ag_tower HAG :=
  repeat (apply agree_out_wbytes;
          [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
            | rewrite ?length_Z_to_le_bytes; unfold GI;
              first [ apply sub_franges_here; cbn; lia | apply sub_franges_later; apply sub_franges_here; cbn; lia ] ]);
  exact HAG.

Local Ltac kregs HR Hfr :=
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.KREGS; repeat split;
  lazymatch goal with |- getr ?R ?r = _ =>
    first [ rewrite (Hfr r eq_refl); assumption
          | let A := fresh "A" in symex_reg HR r as A; rewrite A;
            first [ reflexivity | f_equal; lia
                  | f_equal; change (2 ^ 3) with 8; assumption
                  | lazymatch goal with |- zw ?a = zw ?b =>
                      lazymatch isZcst a with true => lazymatch isZcst b with true =>
                        apply bv_eq; vm_compute; reflexivity end end end ] ]
  end.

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
Local Ltac vcongr := first [ reflexivity | apply pb_mod16 | apply szwrap32_mod16 | rewrite szwrap32_mod16; reflexivity
                           | rewrite Z.mod_mod by lia; reflexivity
                           | rewrite szwrap32_mod16, wrap32_mod, mod_pow2_mod_pow2 by lia; reflexivity
                           | apply mod16_congr; lia
                           | apply mod16_up; lia
                           | rewrite land16_mod; first [apply mod16_congr; lia | apply mod16_up; lia]
                           | rewrite ?szwrap32_mod16, ?Z.mod_mod by lia; first [apply mod16_congr; lia | apply mod16_up; lia] ].
Local Ltac vwrap := first [ reflexivity | apply pb_wrap16 | symmetry; apply wrap16_id; lia
                          | rewrite wrap16_mod'; reflexivity | rewrite wrap16_mod', szwrap32_mod16; reflexivity
                          | rewrite wrap16_mod', wrap32_mod, mod_pow2_mod_pow2 by lia; reflexivity
                          | apply wrap16_id'; lia
                          | apply land16_wrap16; first [apply mod16_congr; lia | apply mod16_up; lia] ].
Local Ltac vrange := first [ apply pb_range | lia | apply Z.mod_pos_bound; lia | apply land16_range ].
(* [comment removed for export] *)
Local Ltac rbm := first [ assumption | apply szwrap16_mod; assumption | apply szwrap16_mod; lia
                        | lazymatch goal with H : RBr _ _ _ |- _ => exact H end ].

(* [comment removed for export] *)
Local Ltac st_flush vnorm :=
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); st_eq;
  [ vnorm; f_equal;
    [ f_equal; [lia | apply byte0_eq; unfold sb_nb; first [eapply nb_eqm2 | eapply nb_eqm2']; [lia | rbm | vnorm; vcongr]]
    | lia
    | apply byte1_eq2; unfold sb_nb; first [eapply nb_eqm2 | eapply nb_eqm2']; [lia | rbm | vnorm; vcongr] ]
  | lia
  | first [reflexivity | vnorm; apply srl_eq'u; [vrange | vwrap | lia]]
  | first [reflexivity | vnorm; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; lia] ].
(* [comment removed for export] *)
Local Ltac rb_flush r HR vnorm :=
  unfold RBr; let A := fresh "A" in symex_reg HR r as A; rewrite A, u_zw, mod_pow2_mod_pow2 by lia;
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); rewrite upd4_bi_buf;
  vnorm; apply srl_eq'u; [vrange | vwrap | lia].
Local Ltac bv_flush r HR vnorm :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid;
  vnorm; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; lia.
(* [comment removed for export] *)
Local Ltac st_keep vnorm :=
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); st_eq;
  [ reflexivity
  | reflexivity
  | first [reflexivity | vnorm; unfold sb_nb; first [eapply nb_eqm2 | eapply nb_eqm2']; [lia | rbm | vnorm; vcongr]]
  | first [reflexivity | vnorm; repeat (rewrite (szwrap_small 32) by lia); lia] ].
Local Ltac rb_keep r HR vnorm :=
  unfold RBr; let A := fresh "A" in symex_reg HR r as A; rewrite A, u_zw, mod_pow2_mod_pow2 by lia;
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); rewrite upd4_bi_buf;
  vnorm; unfold sb_nb; first [eapply nb_eqm2 | eapply nb_eqm2']; [lia | rbm | vnorm; vcongr].
Local Ltac bv_keep r HR vnorm :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid;
  vnorm; repeat (rewrite (szwrap_small 32) by lia); lia.
Local Ltac pure_fin HP := first [exact HP | apply PURE_send; [exact HP | lia | unfold sb_room, Buf_size; intros; lia]].

(* [comment removed for export] *)
Local Ltac site_fin Hms HR Hfr HB HP HAG tst tregs :=
  lazymatch type of Hms with
  | msteps _ _ (mkst ?R _ ?M _) =>
      br_fwd HB M;
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ split; [eapply BR_eqst; [exact HB2|]; clear HB2; tst
                        | split; [pure_fin HP | ag_tower HAG] ]
                 | tregs ]
      end
  end.

(* [comment removed for export] *)
Local Ltac site_finx Hms HR Hfr HB HP HAG tst tregs :=
  lazymatch type of Hms with
  | msteps _ _ (mkst ?R _ ?M _) =>
      br_fwd HB M;
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ split; [eexists; eapply BR_eqst; [exact HB2|]; clear HB2; tst
                        | split; [pure_fin HP | ag_tower HAG] ]
                 | tregs ]
      end
  end.

(* [comment removed for export] *)
Local Ltac cnt_reg HR :=
  lazymatch goal with |- getr ?R ?r = _ =>
    let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
    rewrite ?lxor_ltb1 by lia; rewrite ?Z.eqb_refl;
    try (replace (_ =? _) with false by (symmetry; apply Z.eqb_neq; lia));
    vm_compute; reflexivity
  end.

Local Ltac kd H := destruct H as (K10 & K11 & K12 & K13 & K16 & K17 & K5 & K6 & K7 & K28 & K29 & K30 & K31 & K20 & K21 & K22 & K2).
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma z10k : forall regs m0 m s n nl cnt,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_5.FXG.Walk.CI m0 m s -> XZREGS regs n nl cnt s -> 0 <= n <= mc -> 0 <= nl < 65536 -> 2 <= cnt < 200 ->
  0 <= ds_bi_valid s <= 13 ->
  let s' := send_bits s (cnt - 2) 3 in
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_send_tree + 0x8c0)) : word) m s6u_rom) (mkst R (TGT nl) m' s6u_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_5.FXG.Walk.CI m0 m' s'
    /\ (GREGS R n 0 nl
        /\ (forall r : reg, reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.CLOBI = false -> getr R r = getr regs r)).
Proof.
  intros regs m0 m s n nl cnt (HB & HPu & HAG) HX Hn Hnl Hcnt Hbv. cbv zeta.
  open_br HB HPu. xzregs HX. kd HK.
  pose proof (u64_range (getr regs 26)) as U26.
  unfold TGT. destruct (Z.eqb_spec nl 0) as [Enl|Enl].
  - subst nl. run_open 60%nat [false; false] NoReads XZP
        [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; 0; 0; 0; 0; 0; 0; SP; cnt; 0; bv_unsigned (getr regs 26)]. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    site_fin Hms HR Hfr HB HPu HAG ltac:(st_keep nf)
      ltac:(split; [| fr_weak Hfr]; unfold GREGS; split; [kregs HR Hfr|]; repeat split; reg1 HR Hfr).
  - run_open 60%nat [false; true] NoReads XZP
        [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; 0; nl; 0; 0; 0; 0; SP; cnt; 0; bv_unsigned (getr regs 26)]. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    site_fin Hms HR Hfr HB HPu HAG ltac:(st_keep nf)
      ltac:(split; [| fr_weak Hfr]; unfold GREGS; split; [kregs HR Hfr|]; repeat split; reg1 HR Hfr).
Qed.

Lemma z10f : forall regs m0 m s n nl cnt,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_5.FXG.Walk.CI m0 m s -> XZREGS regs n nl cnt s -> 0 <= n <= mc -> 0 <= nl < 65536 -> 2 <= cnt < 200 ->
  14 <= ds_bi_valid s <= 16 -> ds_pending s + 2 <= PBL ->
  let s' := send_bits s (cnt - 2) 3 in
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_send_tree + 0x33c)) : word) m s6u_rom) (mkst R (TGT nl) m' s6u_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_5.FXG.Walk.CI m0 m' s'
    /\ (GREGS R n 0 nl
        /\ (forall r : reg, reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.CLOBI = false -> getr R r = getr regs r)).
Proof.
  intros regs m0 m s n nl cnt (HB & HPu & HAG) HX Hn Hnl Hcnt Hbv Hroom. cbv zeta.
  open_br HB HPu. xzregs HX. kd HK.
  pose proof (u64_range (getr regs 26)) as U26.
  assert (Emod : (cnt + 65534) mod 2 ^ 16 = cnt - 2) by (rewrite (mod16_up (cnt + 65534) (cnt - 2)) by lia; apply Z.mod_small; lia).
  assert (Hchk2 : zaluw ALU_SRL ((cnt + 65534) mod 2 ^ 16) (Z.lxor (ds_bi_valid s) (-1)) = 0) by (rewrite Emod; apply srl_check0u; lia).
  unfold TGT. destruct (Z.eqb_spec nl 0) as [Enl|Enl].
  - subst nl. run_open 120%nat [false; false; false; false; false; false; false; false; false; false; true; false]
        [RVal (EVar 34); RVal (EVar 33); RVal (EVar 35)] XZP
        [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; 0; 0; 0; 0; 0; 0; SP; cnt; 0; bv_unsigned (getr regs 26)]. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    site_fin Hms HR Hfr HB HPu HAG ltac:(st_flush nf)
      ltac:(split; [| fr_weak Hfr]; unfold GREGS; split; [kregs HR Hfr|]; repeat split; reg1 HR Hfr).
  - run_open 120%nat [false; false; false; false; false; false; false; false; false; false; true; true]
        [RVal (EVar 34); RVal (EVar 33); RVal (EVar 35)] XZP
        [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; 0; nl; 0; 0; 0; 0; SP; cnt; 0; bv_unsigned (getr regs 26)]. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    site_fin Hms HR Hfr HB HPu HAG ltac:(st_flush nf)
      ltac:(split; [| fr_weak Hfr]; unfold GREGS; split; [kregs HR Hfr|]; repeat split; reg1 HR Hfr).
Qed.

Lemma z138k : forall regs m0 m s n nl cnt,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_5.FXG.Walk.CI m0 m s -> XZREGS regs n nl cnt s -> 0 <= n <= mc -> 0 <= nl < 65536 -> 10 <= cnt < 200 ->
  0 <= ds_bi_valid s <= 9 ->
  let s' := send_bits s (cnt - 10) 7 in
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_send_tree + 0x918)) : word) m s6u_rom) (mkst R (TGT nl) m' s6u_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_5.FXG.Walk.CI m0 m' s'
    /\ (GREGS R n 0 nl
        /\ (forall r : reg, reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.CLOBI = false -> getr R r = getr regs r)).
Proof.
  intros regs m0 m s n nl cnt (HB & HPu & HAG) HX Hn Hnl Hcnt Hbv. cbv zeta.
  open_br HB HPu. xzregs HX. kd HK.
  pose proof (u64_range (getr regs 26)) as U26.
  unfold TGT. destruct (Z.eqb_spec nl 0) as [Enl|Enl].
  - subst nl. run_open 60%nat [false; false] NoReads XZP
        [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; 0; 0; 0; 0; 0; 0; SP; cnt; 0; bv_unsigned (getr regs 26)]. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    site_fin Hms HR Hfr HB HPu HAG ltac:(st_keep nf)
      ltac:(split; [| fr_weak Hfr]; unfold GREGS; split; [kregs HR Hfr|]; repeat split; reg1 HR Hfr).
  - run_open 60%nat [false; true] NoReads XZP
        [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; 0; nl; 0; 0; 0; 0; SP; cnt; 0; bv_unsigned (getr regs 26)]. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    site_fin Hms HR Hfr HB HPu HAG ltac:(st_keep nf)
      ltac:(split; [| fr_weak Hfr]; unfold GREGS; split; [kregs HR Hfr|]; repeat split; reg1 HR Hfr).
Qed.

Lemma z138f : forall regs m0 m s n nl cnt,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_5.FXG.Walk.CI m0 m s -> XZREGS regs n nl cnt s -> 0 <= n <= mc -> 0 <= nl < 65536 -> 10 <= cnt < 200 ->
  10 <= ds_bi_valid s <= 16 -> ds_pending s + 2 <= PBL ->
  let s' := send_bits s (cnt - 10) 7 in
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_send_tree + 0x5b8)) : word) m s6u_rom) (mkst R (TGT nl) m' s6u_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_5.FXG.Walk.CI m0 m' s'
    /\ (GREGS R n 0 nl
        /\ (forall r : reg, reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.CLOBI = false -> getr R r = getr regs r)).
Proof.
  intros regs m0 m s n nl cnt (HB & HPu & HAG) HX Hn Hnl Hcnt Hbv Hroom. cbv zeta.
  open_br HB HPu. xzregs HX. kd HK.
  pose proof (u64_range (getr regs 26)) as U26.
  assert (Emod : (cnt + 65526) mod 2 ^ 16 = cnt - 10) by (rewrite (mod16_up (cnt + 65526) (cnt - 10)) by lia; apply Z.mod_small; lia).
  assert (Hchk2 : zaluw ALU_SRL ((cnt + 65526) mod 2 ^ 16) (Z.lxor (ds_bi_valid s) (-1)) = 0) by (rewrite Emod; apply srl_check0u; lia).
  unfold TGT. destruct (Z.eqb_spec nl 0) as [Enl|Enl].
  - subst nl. run_open 120%nat [false; false; false; false; false; false; false; false; false; false; true; false]
        [RVal (EVar 34); RVal (EVar 33); RVal (EVar 35)] XZP
        [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; 0; 0; 0; 0; 0; 0; SP; cnt; 0; bv_unsigned (getr regs 26)]. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    site_fin Hms HR Hfr HB HPu HAG ltac:(st_flush nf)
      ltac:(split; [| fr_weak Hfr]; unfold GREGS; split; [kregs HR Hfr|]; repeat split; reg1 HR Hfr).
  - run_open 120%nat [false; false; false; false; false; false; false; false; false; false; true; true]
        [RVal (EVar 34); RVal (EVar 33); RVal (EVar 35)] XZP
        [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; 0; nl; 0; 0; 0; 0; SP; cnt; 0; bv_unsigned (getr regs 26)]. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    site_fin Hms HR Hfr HB HPu HAG ltac:(st_flush nf)
      ltac:(split; [| fr_weak Hfr]; unfold GREGS; split; [kregs HR Hfr|]; repeat split; reg1 HR Hfr).
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Ltac frc3 a b c := let r := fresh "r" in let Hr := fresh "Hr" in intros r Hr; rewrite (a r Hr), (b r Hr); exact (c r Hr).

Lemma z10b : forall regs m0 m s1 n nl cnt,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_5.FXG.Walk.CI m0 m s1 -> XZREGS regs n nl cnt s1 -> 0 <= n <= mc -> 0 <= nl < 65536 -> 2 <= cnt < 200 ->
  sb_room PBL s1 3 ->
  exists R m',
    msteps s6u_segs (mkst regs (XZ10 s1) m s6u_rom) (mkst R (TGT nl) m' s6u_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_5.FXG.Walk.CI m0 m' (send_bits s1 (cnt - 2) 3)
    /\ (GREGS R n 0 nl /\ (forall r : reg, reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.CLOBI = false -> getr R r = getr regs r)).
Proof.
  intros regs m0 m s1 n nl cnt HC HX Hn Hnl Hcnt Hroom.
  pose proof HC as (_ & (HBI & _) & _). destruct HBI as (Hbv & Hbb & Hpd).
  unfold sb_room, Buf_size in Hroom. unfold XZ10.
  destruct (Z.leb_spec 14 (ds_bi_valid s1)) as [C2|C2].
  - exact (z10f regs m0 m s1 n nl cnt HC HX Hn Hnl Hcnt ltac:(lia) ltac:(lia)).
  - exact (z10k regs m0 m s1 n nl cnt HC HX Hn Hnl Hcnt ltac:(lia)).
Qed.

Lemma z138b : forall regs m0 m s1 n nl cnt,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_5.FXG.Walk.CI m0 m s1 -> XZREGS regs n nl cnt s1 -> 0 <= n <= mc -> 0 <= nl < 65536 -> 10 <= cnt < 200 ->
  sb_room PBL s1 7 ->
  exists R m',
    msteps s6u_segs (mkst regs (XZ138 s1) m s6u_rom) (mkst R (TGT nl) m' s6u_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_5.FXG.Walk.CI m0 m' (send_bits s1 (cnt - 10) 7)
    /\ (GREGS R n 0 nl /\ (forall r : reg, reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.CLOBI = false -> getr R r = getr regs r)).
Proof.
  intros regs m0 m s1 n nl cnt HC HX Hn Hnl Hcnt Hroom.
  pose proof HC as (_ & (HBI & _) & _). destruct HBI as (Hbv & Hbb & Hpd).
  unfold sb_room, Buf_size in Hroom. unfold XZ138.
  destruct (Z.leb_spec 10 (ds_bi_valid s1)) as [C2|C2].
  - exact (z138f regs m0 m s1 n nl cnt HC HX Hn Hnl Hcnt ltac:(lia) ltac:(lia)).
  - exact (z138k regs m0 m s1 n nl cnt HC HX Hn Hnl Hcnt ltac:(lia)).
Qed.

Lemma z_arm : forall regs m0 m s n pl nl k mx mn,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_5.FXG.Walk.CI m0 m s -> DREGS regs n pl 0 nl k mx mn -> 0 <= n <= mc -> 0 <= nl < 65536 ->
  2 <= k -> mn <= k + 1 -> k + 1 <= 138 -> 0 <= mn < 10 -> 0 <= mx <= 138 -> (pl = -1 \/ 0 <= pl <= 15) ->
  let cs := if k + 1 <=? 10 then [(BC 17, BL 17); (k + 1 - 3, 3)] else [(BC 18, BL 18); (k + 1 - 11, 7)] in
  sbs_ok PBL s cs ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_send_tree + 0x100)) : word) m s6u_rom) (mkst R (TGT nl) m' s6u_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_5.FXG.Walk.CI m0 m' (sbs_run s cs)
    /\ GREGS R n 0 nl
    /\ (forall r : reg, reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.CLOBI = false -> getr R r = getr regs r).
Proof.
  intros regs m0 m s n pl nl k mx mn HC HD Hn Hnl Hk Hkm Hk1 Hmn Hmx Hpl. cbv zeta.
  destruct (Z.leb_spec (k + 1) 10) as [Ck|Ck]; cbn [sbs_ok sbs_run]; intros (_ & Hr1 & _ & Hr2 & _).
  - destruct (z10a regs m0 m s n pl nl k mx mn HC HD Hn Hnl ltac:(lia) Hkm Hmn Hmx Hpl Hr1) as (R1 & m1 & Hms1 & HC1 & HX1 & Hfr1).
    replace (k + 1 - 3) with (k - 2) by lia.
    destruct (z10b R1 m0 m1 _ n nl k HC1 HX1 Hn Hnl ltac:(lia) Hr2) as (R2 & m2 & Hms2 & HC2 & HG2 & Hfr2).
    exists R2, m2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HC2|]. split; [exact HG2|]. intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
  - destruct (z138a regs m0 m s n pl nl k mx mn HC HD Hn Hnl ltac:(lia) Hkm Hmn Hmx Hpl Hr1) as (R1 & m1 & Hms1 & HC1 & HX1 & Hfr1).
    replace (k + 1 - 11) with (k - 10) by lia.
    destruct (z138b R1 m0 m1 _ n nl k HC1 HX1 Hn Hnl ltac:(lia) Hr2) as (R2 & m2 & Hms2 & HC2 & HG2 & Hfr2).
    exists R2, m2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HC2|]. split; [exact HG2|]. intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition SL (s : deflate_state) (n pl c k mx mn : Z) : deflate_state :=
  send_tree_loop (Z.to_nat (mc + 1 - n)) s t mc n pl c k mx mn.
Definition OK (s : deflate_state) (n pl c k mx mn : Z) : Prop :=
  send_tree_ok PBL (Z.to_nat (mc + 1 - n)) s t mc n pl c k mx mn.

Lemma SL_step : forall s n pl c k mx mn, 0 <= n <= mc -> 1 <= mn ->
  SL s n pl c k mx mn =
    (let nl := Len s t (n + 1) in
     if (k + 1 <? mx) && (c =? nl) then SL s (n + 1) pl nl (k + 1) mx mn
     else let '(mx', mn') := tree_counts c nl in
          SL (sbs_run s (st_calls s mn c pl (k + 1))) (n + 1) c nl 0 mx' mn').
Proof.
  intros s n pl c k mx mn Hn Hmn. unfold SL.
  replace (Z.to_nat (mc + 1 - n)) with (Datatypes.S (Z.to_nat (mc + 1 - (n + 1)))) by lia.
  rewrite send_loop_S by exact Hmn. replace (n <=? mc) with true by (symmetry; apply Z.leb_le; lia). cbv zeta.
  destruct ((k + 1 <? mx) && (c =? Len s t (n + 1))); [reflexivity|].
  destruct (tree_counts c (Len s t (n + 1))); reflexivity.
Qed.

Lemma SL_out : forall s n pl c k mx mn, mc < n -> SL s n pl c k mx mn = s.
Proof. intros. unfold SL. apply send_loop_out. lia. Qed.

Lemma OK_step : forall s n pl c k mx mn, 0 <= n <= mc ->
  OK s n pl c k mx mn ->
    (let nl := Len s t (n + 1) in
     if (k + 1 <? mx) && (c =? nl) then OK s (n + 1) pl nl (k + 1) mx mn
     else let '(mx', mn') := tree_counts c nl in
          sbs_ok PBL s (st_calls s mn c pl (k + 1))
          /\ OK (sbs_run s (st_calls s mn c pl (k + 1))) (n + 1) c nl 0 mx' mn').
Proof.
  intros s n pl c k mx mn Hn H. unfold OK in *.
  replace (Z.to_nat (mc + 1 - n)) with (Datatypes.S (Z.to_nat (mc + 1 - (n + 1)))) in H by lia.
  cbn [send_tree_ok] in H. replace (n <=? mc) with true in H by (symmetry; apply Z.leb_le; lia).
  cbv zeta in H. exact H.
Qed.

(* [comment removed for export] *)
Definition cnts (pl c : Z) : Z * Z := if c =? 0 then (138, 3) else if c =? pl then (6, 3) else (7, 4).

Lemma cnts_tree_counts : forall c nl, tree_counts c nl = cnts c nl.
Proof. intros c nl. unfold tree_counts, cnts. rewrite (Z.eqb_sym c nl). reflexivity. Qed.

Definition BND (pl c k mx mn : Z) : Prop :=
  (pl = -1 \/ 0 <= pl <= 15) /\ 0 <= c <= 15 /\ 0 <= k < mx /\ (mx, mn) = cnts pl c.

Lemma BND_facts : forall pl c k mx mn, BND pl c k mx mn ->
  (mx = 138 \/ mx = 6 \/ mx = 7) /\ (mn = 3 \/ mn = 4) /\ (c = 0 -> mn = 3) /\ (c <> 0 -> c <> pl -> mn = 4) /\ (c <> 0 -> c = pl -> mn = 3).
Proof.
  intros pl c k mx mn (_ & _ & _ & E). unfold cnts in E.
  destruct (Z.eqb_spec c 0); [injection E; intros; subst; lia|].
  destruct (Z.eqb_spec c pl); injection E; intros; subst; lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition FIN (m0 : word -> option byte) (regs : bvmap 5 word) (pc : word) (m : word -> option byte) (s' : deflate_state) : Prop :=
  exists R m', msteps s6u_segs (mkst regs pc m s6u_rom) (mkst R ((waddr! (AddrU.f_send_tree + 0x944)) : word) m' s6u_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_5.FXG.Walk.CI m0 m' s' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_5.FXG.Walk.KREGS R
    /\ (forall r : reg, reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.CLOBI = false -> getr R r = getr regs r).

Local Ltac frc2 a b := let r := fresh "r" in let Hr := fresh "Hr" in intros r Hr; rewrite (a r Hr); exact (b r Hr).

Lemma FIN_step : forall m0 regs pc m R1 pc1 m1 s',
  msteps s6u_segs (mkst regs pc m s6u_rom) (mkst R1 pc1 m1 s6u_rom) ->
  (forall r : reg, reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.CLOBI = false -> getr R1 r = getr regs r) ->
  FIN m0 R1 pc1 m1 s' -> FIN m0 regs pc m s'.
Proof.
  intros m0 regs pc m R1 pc1 m1 s' Hms1 Hfr1 (R2 & m2 & Hms2 & HC & HK & Hfr2).
  exists R2, m2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HC|]. split; [exact HK|]. frc2 Hfr2 Hfr1.
Qed.

Lemma L_facts : forall i, 0 <= i <= mc + 1 -> 0 <= L i < 65536 /\ (i <= mc -> L i <= 15).
Proof.
  intros i Hi. pose proof Hmc as Hmc'. split.
  - unfold Len. apply Hdl. lia.
  - intros Hle. apply (proj2 (Hlen i ltac:(lia))).
Qed.

Lemma CI_PURE : forall m0 m s, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_5.FXG.Walk.CI m0 m s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_5.FXG.Walk.PURE s.
Proof. intros m0 m s (_ & P & _). exact P. Qed.

(* [comment removed for export] *)
Lemma latch : forall m0 R m s' n pl' c' k' mx' mn',
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_5.FXG.Walk.CI m0 m s' -> JREGS R n pl' c' k' mx' mn' -> 0 <= n <= mc -> 0 <= c' < 65536 ->
  0 <= k' < 200 -> 0 <= mx' < 200 -> 0 <= mn' < 10 -> (pl' = -1 \/ 0 <= pl' <= 15) ->
  (forall R', HREGS R' (n + 1) pl' c' k' mx' mn' -> n + 1 <= mc ->
     FIN m0 R' ((waddr! (AddrU.f_send_tree + 0xc0)) : word) m (SL s' (n + 1) pl' c' k' mx' mn')) ->
  FIN m0 R ((waddr! (AddrU.f_send_tree + 0xb4)) : word) m (SL s' (n + 1) pl' c' k' mx' mn').
Proof.
  intros m0 R m s' n pl' c' k' mx' mn' HC HJ Hn Hc Hk Hmx Hmn Hpl HIH.
  destruct (latch_blk _ _ _ _ _ _ _ _ _ _ _ HH R m n pl' c' k' mx' mn' HJ Hn Hc Hk Hmx Hmn Hpl) as (R' & Hms & HRg & Hfr).
  eapply FIN_step; [exact Hms | exact Hfr|].
  unfold SendTree6u_1.SNEXT. destruct (Z.eqb_spec (n + 1) (mc + 1)) as [En|En].
  - rewrite SL_out by lia. exists R', m. split; [apply mst_refl|]. split; [exact HC|].
    split; [exact (proj1 HRg) | intros r Hr; reflexivity].
  - apply HIH; [exact HRg | lia].
Qed.

Section Level.
Variable m0 : word -> option byte.

Lemma level : forall f n, 0 <= n -> mc + 1 - n <= Z.of_nat f ->
  forall regs m s pl c k mx mn,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_5.FXG.Walk.CI m0 m s -> HREGS regs n pl c k mx mn -> n <= mc -> BND pl c k mx mn -> c = L n ->
    OK s n pl c k mx mn -> FIN m0 regs ((waddr! (AddrU.f_send_tree + 0xc0)) : word) m (SL s n pl c k mx mn).
Proof.
  ltac2:(KReplay.run1z (kr_t_SendTree6u_5 ()) [] "#/{5p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g0000S10g000OQ!s-$10S11g001NS12g001jS13f0O2S14Q!s8$2HS15g002eS16p,2mcg003BS17g003`S18O1O2S19f!s,$:g004ES1;f2O1O2g004eg005QS1<g005oS1=g006TS1>Q!sb$1S1?O1S1@g0079S1AQ1<Q1>!s%4!sR&BO1S1CO1S1D!s7%EO1S1FO1S1GO2S1HQ1Gg007\Q!sp&CO1O1O1pB1!ut$Ig008>S1JQ11!s%/g009dS1Kp,1Fp,4mem0p,1Sp,1pp,3PBLp,2dsp,2m0f6f5O9S1Lg00;6S1M!sO%2spp,1t!vB$f8f;f5f4f3f2f1O;S1NQ12f<!sC$O2S1Og00<KS1Pf7f6!sP%O5S1Qg00=gS1RQ11f7g00>AS!t&$dsp,1tf>O3O3S1Tg00?[S1Uf:f?f9f8!sl%O7S1Vg00A6S1W!ty%=g00BRS1XQ1FQ17!vq1=!s+'!s%+>!s+1!w_$YO1S1Z!w3%[!vk%!s$%S1\!s51]g00C5S1^O3S1_f<g00CQS1`f;f@f:!tv'O7O5S1a!wW%!s+Ai202mnpB1120i212mx!s2$1i221k!s1$2i231c!s1$3i242pl!s2$4i251s!s1$5i261m!s1$6i274reg!s?%7!t8181!t7%8S1bi291fpB0129!y4$4Q12Q1:Q1;g00DlS1cO1O2Q1HQ1IQ!ya4Q1LQ1NQ1OQ1QQ1TQ!wZ$EKQ1ag00EjS1d!su$5Q19f@O2S1eQ1;Q!sz'2Q1eQ13O2S1fg00FQS1g!s~'2Q11f0i2:1x!tl$:!s9%!z}%G6Q12f1f0O2O1i2;1y!sJ$;!sP%S1h!t#$eg00GTS1i!s^$eO2!tJ'!t%$!s|'3O!sx$nS1jQ10!uP-;!s%$!sP-!s1-0Q!s|&;f0O1O2!tG'kQ1cQ13!sD'3O2O<O<f>O4Q!uY$HS!zX'!~B&l!s6$=!s%1!sB&mO1S1n!z0'oO2S1pg00I;S1q!t3$l!vc&3Q1oO2Q!s<$g00IWQ1l!s9$S1rO2!xj/S1s!sX'lO2S1tg00J4S1ug00JP!s]%f1O3pB0!y@$<2Ha!uR$<S1vQ1tQ1u!sf'!t$/!sF$wp-0!wh+K4S1xg00KTS1y!w$$L@S1zQ!s3'`S1{!sS${!sV%M>S1|Q11O1f2g00M\S1}Q11f2O2S1~O4S20f1Q!sI&O4g00N:S21!s5$g00NXS22g00O<S23!s;'OgS24g00PFS25Q25g00PfS26g00QFS27Q!sQ&Q24Q!sG$Q!sB%jS28!td%RUS!{}$g00S8S!xr$g00S[S2;!u3$8O2S2<g00T>S2=!s9$7!x,%2S2>O3S2?Q!sQ&>!xH-2@O2S2AO3g00TaS2BQ!sc&3O2S2C!uU$UHS2DO7g00UhS2EQ25O1Q22!u&7Q!uA9Q!u<$Q2AQ2BQ2<O4Q2DO7Q!sr&g00VJS2F!s`7f4O6S2GO8O8g00Vn!sJ,6O2S2Hg00WPf0f2Q1ig00XBS2Ig00XbS2JO2Q1RQ!s6$YBf0f2O2Q2JO3dg00Yn!u\%f1O3O4S2Ki2=4__ffpB212=i2>8__varmap!s8$>i2?5__wit!s5$?i2@4__x1!zP$@i2A4__x!}2%Ai2B4__p!sB%B!zI+!#4,&6f0!wb/Lf!s,$M!w9$Q12f2f1O2f4!#7>112@!s+$A!s+$Bf0g00ZMS2NfD!#;B$3f7O5i2C7__arith!tv$Ci2D8__sat113!s8$Di2E!s8'4!s8$Ei2F3Hf0!s3$FO2i2G3Hok!u4$Gi2H2Ec!s2$Hi2I2HB!s2$Ii2J2Hn!s2$Ji2K3HRg!s3$Ki2L2HC!s2$L!s+$!#4W$!v'%!v?%3!s+$4!s+$5!s+$6!s+$7i2M2H!#8P$Mi2N3Hn!sc%N!s+$8Q10Q1b!vh$!#8i/ZjS2Of3O1!#8mPp,3Hmcg00[IS2P!#3R$!#>h%Q1qQ19g00[dp,1tO1O2O2g00]=f;!#<A'3O6Q2Pg00^_S2QQ!#>|$8!#6S&!#=g'CO1S2R!#=E'2SO3Q!sU12@O1S2TO3!sj0mO1S2UO3O!zu$P!sZ,7!#7N&!}x&VO3S2W!sC0BO1S2XO3!s`%!s@%:Q13O3S2Y!t4+!s`%Z!yy%!uA%_9S2[Q2YO1S2\Q2[!sR&;f<O3S2]O1!s7&9Q2XO3!za/Q2\Q2]!sE,!t&$^!sH/O2!s$%!uC09Q!v/19Q!v#-9Q!uw22Z!u3,XO3S2_O2S2`!u[,;!u[&aQ!tJ'!s`$[Q2aO1S2b!uI,<f=O3S2c!uI+:!uI6bQ2c!sE,V!sE1!uD&!#Cz&@Q1_f?Q1`f>fCf=f<!yA%O7O5f0!uW,;!ug2;!ug/;Q!x`8;!vm&d!s6,!xK2>!un&e!uT'!sX&f!u{1eO1S2g!u{,?f@O3S2h!u{+=!vv&i!u~1gQ2h!sH,!t$$j!v%6!wk&f!tS,!ss$kO2S2l!t{,?!t{&mQ!sl'!tn'!{Z$n!tn,@fAO3S2o!tn+>!sy&p!tn1nQ2o!sH,!tn$q!tn3!wo+DQ1_fCQ1`fBfGfAf@f?f>f=!wo,2qQ2p!v|/B!u#&r!te'!xz-!u1'rO1S2s!u1,CfDO3S2t!u1+A!yv6sQ2t!sE,!u-$u!u-4!tU+C!tU&vQ!sL'!tK'vO1S2w!tK,DfEO3S2x!tK+B!tK6wQ2x!sE,!{C4!vN+HQ1_fGQ1`fFfKfEfDfCfBfA!vN&!sg%E!ti$!tv+!v=4!s?%F!sL$O1S2y!s;,GfHO3S2z!tz+E!tz6yQ2z!sE,!tz5!t4/G!t4+{!s;,HfIO3S2|!t4+F!t46{Q2|!sE,!t42!v-+LQ1_fKQ1`fJfOfIfHfGfFfE!yV'!t@'I!tU&!s8,JfK!s7$!t`&!tO6!sP+!sb'!s5%KfL!v{+I!tg4fDQ1PfLfKfJfIfHO5!#3B/Mg00_RS2}!#8~$3Q!#;1&fM!#?U$MQ17Q1nO1S2~!}~-!sL'L!sL%LQ!sD%!sB0KO2Q1qfKfJ!|o%Rg00`0S3!#A#%O2S31g00`PS3!#MG%fJfIO4g00a0S33fMfLO2!#5G%!v}'QQ1_fPQ1`fOfTfNfM!uQ%!#6F2OQ!uI6OO2S34Q12fO!t~&S35!u'%35!u10N!u1%NfM!u1&Q31Q!tt+MfLO4Q33fPfO!to+!se/P!v4%P!v4134Q1qfOfN!sz7NfM!sz%QfP!sz%!ui+UQ1_fTQ1`fSfXfRfQfP!sl$!ui&!tC'RO2S36Q12fR!tF26Q1qfRfQ!tF7QfP!tF%TfS!tF&!u@/S!v#%SfR!sc7RfQ!sc%UfTO2O3!u%+YQ1_fXQ1`fWf\fVfUfT!sj$!u%2U!t+%!sd%!t+4UfT!t+%XfWO2O3g00bMQ16f_!#GG,37Q!#Ti-_O2S38Q1;Q2OfaO1O1S39!wT$Q38Q16Q1;faO!#Ll,O2S3:Q!#T|2pB!#Tw'hQ38!sb$iQ11Q38O2Q39!sK01Q!#FJ%:S3;!t/&O1S3<O1Q!#TYNk!u&&Q3<!s^'!sa'2O!sa&3;g00cmS3=fa!uB+!#U7&a!uG$<O<O<f]O4Q3:g00dQS3>fbO!uR%3Q1;fb!#G0$pQ1sQ1vQ1w!tl'xQ1yO1Q!#R\%!#RQ$Q1~!#R--S3?Q!#R+%!#OKX<Q2B!#Py,!x4&@!#O[%S3AQ!#PR_C!#PR/S3B!#PU,e6S3C!sz\?!sz+D!sVB?!sV$!y0$3@Q2>O3S3E!sd&O7O8O8Q2HQ2K!#P[$!#PO$!#PF$!xy$@!s+$A!w['2f0f!vB$F!|D&!s3$G!|T+Q16f2!{x/H!{V&HQ16f3!s@/IO2!#Y\0!#PH-f0!#P8$dfWfcO!#Oc$C!#O{$!#Oo&O4cstr!s4$O!#Ov&!#35-Q!#dE,Q37O3S3J!~A$Q3J!#co3!s%5E!#c>+!s$/S3K!~}%2Q37!#NA'2!t;016f`!u`/LO3S3MQ2~!uf'!tw23M!tf&MQ!t+-L!t+=a!t+/NO3!t%-!#5L'^Q1_f]Q1`f\faf[fZfYfXfW!#5L1!t$3b!t$/OO3S3P!tj&P!tj-16fc!sO/Q!ty=d!sN/R!ty0g00eZf_fdf^f]f\f[fZ!#6=/dO2S3S!#6=%f!wC%T!v;&S!#6=%f!#6=2U!#6=AS!sb$!#6=$SO2Q3T!sK/!#61$!t:&V!#61VfO1Q3V!#61=Q3=ff!u1+!#6+&f!#6+,bO4Q3UQ3>fg!#6#-g!#6#I!#5jD!#5,D!#4X+Q!#4S93BQ3A!#3FLS3W!t}&3FQ!#36,f!w{$X!#\:$3O2S3Y!~s=S3Z!~v'if\fh!~v7!~n/fTO9Q1Sf_!~a%RO3!wR$Ip-0g00g:S3[g00gXS3\Q16f]!zi/]f\O2S3^g00h5S3_f^f!#NY%Uf`Q16fe!sT/`f_f0Q3!{+$O7Q!#E+&!t7%hRS3a!sf%!#W`$imS3b!#s:$fbg00kGS3cfbf]f`faQ37O5S3dO3S3eQ1Ug00lcS3ffbQ3!{x$gQ16fg!tL/hf`f!#73$f0O7O2i2P3mx'i2Q3mn'n200112:00012012P12Qn010!s#$2!#i#$R2nl!vR$Rg00n>S3iQ1JQ1Sf`!vY%`O3S3j!v\%Q1JQ3[Q!vR%^!tV/kf]O2Q3_f_!vJ%S3lQ1`faQ16ff!sO/mf`f0Q3kf]f\!vM-!t$$a!sd%S3nQ1`Q3ffcQ3cfcf^fafbQ3LO5S3oO2S3pQ16fh!s}/qfa!u~-!unES3!#95$RS3s!uf$!#69%cQ1_fbf0O5i2S1d!{$$SQ3!}b%!#9K-!v5$t!s=$!sa0Q3rO5i2T1z!sb$Tg00n\S3u!{f$j!zC+Q3lQ1UfaQ!v/;!sJ$nQ2PQ!yF+cQ3oO3Q1UQ3pQ!uh2O2!ujE!t_%f0Q3tg00o8!#zY/1tf`Q3`g010PS3v!uI%af`fZO4O6S3wO6!u0'[Q3^Q3_f^Q3t!{~,3`f_Q3t!{p8Q3a!sT&!uG$e!u:$gQ3hf`!vt1hO3!uIO!wZ2m!~D%!#e1>!#|}7Q16fp!yd/x!#}5/3y!#;?%q!sJ/z!#;?%S3{Q1!#c{'f<O3S3|Q1Uf:Q16ft!sY/}!#||/3~fvQ16fu!sI-4!#u}'!uN-40O3S41O2!t3&>Q41O3S42eS43Q42!#<$/vO2S44!#<$%xO1O1S45!#<$$44!#<$%x!#<$146!#<$@44!sb$!tg$44O2Q45!#<$4!t:&7!#<$VxO1Q47!#<$Ax!u1+!#<$&x!#<$,tO4S48Q46Q3>fy!#<'-y!vx%9!#<-3!#K+2}Q11f!sR$:!#<5C!#;k,D!#;MB!t;$4!t_'6f!#uJ-4;O2S4<!#;7-f0f{fzO2!#;#@i2U6heq_!#7c%UQ!xy%!uy0!uj61!up8!#Mv,!u{$3O2S4=O4!#Mx`9!s+$?Q3@O3!#KP+!#N1%=!ux+>Q2>O3!#vk1!t%KE!t%%4>!#LE&!#?yGi2V4__x!#r@$V!v7-2Q2MQ!#L#&15Q4;!s4$f3!#}Q/!#u9-Vf0Q1;f}O1f{!#3U$4!#@&B!ww%!#kB+!~r'!#3y&f0OA!$#5$!s+D12Q!s+$Pi2W2k'!s2$Wi2X2c!s2%Xi2Y3pl!s3%Yi2Z2s!s2%Zi2[2m!s2%[i2\2R!s2%\!#6<>3yQ!#5C$3|Q3~!#;?'=Q!$2`%]Q1^g0120S4?!s7%O2dO3Q1GeS4@f<Q1`f;Q40!$1e0!#Cy1!s+;!ua$112P!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\g!#=M$[Q3\Q3Lf_!#@&$af!#5F%AO1g013:S4BQ1RQ2IQ4AQ2J!#cD$!s4$g013ZS4CO3O2Q!sL+!sw&Nf`!sw%bf2!sw%D!sd0DQ4C!#\s,gQ1_ff!#Au/3Ofa!si%cf3!si%EQ1`feQ16fj!~~/Ffdf3!sV$f`!#Af4!sd$!#Ac%gQ3cfgfbfeffQ3RO5O2Q16fl!st/Gfef5!#A]M!#jZ&2IQ4E!uZ%3iQ2IQ2J!uF$!uX&iQ1_fh!uX%f0Q1`fgQ4Gfff5Q3Rfcfb!u05ef5O2S4H!u3&iQ3cfifdfgfhQ3mO5S4IO2S4JQ16fn!u9/Kfgf7!u9Pi2]1b!{D$]S4LQ3u!x9-Qfb!wN%df4!wN%M!uU$Ip-0f0Q1U!u@>p-0Q4H!#C%/iQ4I!#C%$4JQ!ty2!#C%K]S4Nf5Q2Jf0O6Q1UffQ16fk!u{,fef4!u1$faO7g014:!uB$RfcO2S4OQ3_!v}'Pf!#hG&!x2%O!zf0P!s4$!#qr'2I!sm$`fdO2S4Q!sQ/3_fff6O2S4R!s=&!xh&kQ1_fjQ1`fiQ4Kfhf7Q3mfefd!#q-+!s}&hffO2S4S!s}2if9O!$-n$!y5&!tZ-!$9f$S4T!sF&q!$,K$!~q%S4UQ1q!sI%!sX,!sG$S4V!sX$S4W!#Xh%4WQ1qf3f!#\e'g014]!sc%f1!w^$!wL%1!wM$!wP'!$'w$8!th&4UpB1!s;$1128f0Q4Ffif2!th$!s2$O2!u:4_!u:'X!un+11!tt$3S4Y!u@'!#~n&1f0O3S4[!sd,!uF&\!uF&]!uF'!$$Q&3f2O3S4^!uL+5=!uLSZ!uL1fmf=f!#u|+mf=O3g015]p,2fx!$F@/3mem!$FF8ra!#H20p,2HHfr!yJ%qfpfufofnfmflfkfjfi!#@LE3WQ!#UZ+{fnfz!#<VIKfG!#ASI!#AM1!#D5Cg0173S4_!#hLVg017WS4`!$:#%2SO2S4a!#A<&!szYQ!su,TO2S4b!#B3'!s^LUO2S4c!#gJ+7S4d!#BrI<Q2BQ!u9+S4e!#BjBS4f!s_$!#MS&0!$,J10!$,J-0!$,J+12f!vO%!#Bq-S4gf0frff!#G_B!y+%!y$E!$:o,1g018>S4hQ1yg018^S4ig019JS4j!sD%:3S4k!s1&\!uK$}!#:O'lg01;=S4m!s>$O!$HZ%S4nO3Q!s;%1cO2S4o!|v$;fS4pO2S4qQ!t>$Q4iQ!t4$Q!t/$Q4lQ!sp+!ss'1S4rO!~f$sQ4oO3Q!sh%t!sh'!sqF4rO1S4uO2S4vO3!sl/w!sc'!su5q!sAF!s/+w!s8=!t$Gw!swF!uU>uO1S4xO2S4y!uU1z!tA=!t\[!#3N%O3S4{O3O3O3S4|!s/%!s$US4}!#Nf2!s+/~f3!#uj,4!s50f!sL+!$I^%3!s6&4=!s\050O4O4S51!#RTC!#tc\!#O[$CO2S52!#3$&53Q!$G495O6S54O7S55!#w+C!#7@:<RS56!t~U52Q4`Q2C!ts+7O6S58!#x[_!sz&!#RW'?O1S59O2S5:!t5+;!#6dK!#7S+VO2S5!#yY'5=O8O8S5>!vQYQ!u[E!vn:5;O6!u4VXO2S5!#zk'5@!u4%A!u4[!#V9+5=O8S5B!soC!#<R95=Q5@O7S5C!#onE!#={D=6S5DQ!$Qa+YO1S5EO2S5F!uq+GO7S5HO8!s$'S5I!#WlF!s+$V!s+$BS5J!#:O-Q2PQ3Gf3O2S5K!#EK&!$:[$2N!#EL%5L!#Dr'4!#<U'3!$6v3S5M!sB+!sg2N!s?&4f5O3S5O!sA+!s>'!$@U$5P!sv1!#=v&4!$>#$5R!sU,VO3S5S!sO'TQ2QQ5SQ5PO2S5U!#s@+5O2S5VQ1qf5Q5E!$#35!#V=6!#ZT/!s+$BS5Wf0Q12ftQ2~O2fuftfqfQfYfZf^fbO9!#?1Ff2f0OPg01=]S5XQ1HQ1HQ2Pg01>7S5Yg01?@S5Zg01@RS5[p,2fxfsQ4@frg01AYS5\O5Q!s?'0Q!$d}2=!s/'!$d?05]Q1^Q!#Y_$5!#Y_,5^frQ5\O5O3!tT%BjS5_!#im50fvfpfoQ4KfmflO;Q1AQ1@O1S5`!#KF$g01D?f0g01ELO2Q4CO3S5a!ws$Gg01FaS5b!#Kg%5cQ5bfu!s2%d!yW'i2^1r!w0$^O2O2i2_1R!zm$_O2Q!vI-Q5YQ5Z!uy+tQ1_fsQ!v58!ul$O3S5e!sH&!#R=$!uW:wfqfpQ16fo!#V@,5ffnfmO;Q5`Q!uE'Q!u7%vf1O2!{e-!u/&!u&%!#RR'!tn&1`frQ16fw!t&/gfqf@Q!t1&!#Ra%!uY6vQ1_fu!uY35e!s:&!uK@yfsfrQ3zfpfo!u<8x!wM%h!u?5!tW5wQ1_fv!tW11Q5e!s:&!tW>1fzftfsQ16fr!ux/ifqfp!tf3bf!$2M$5jQ5bfy!w,7!v}+xQ1_fwQ1`!#p,${!t'/kfufDQ16fs!s</lfrfq!w4&!uU1yQ1_fx!uU13Q5e!s:&!uU>4f}fwfvQ40ftfs!uF56!uF%mQ5bf|!uF8!t$;5f~!w?%6fv!u</nfuft!t757!t7%oQ5bf}!t75!vU+|Q1_f{Q1`fzQ16p+01@!t+/pfyfHQ5gfvfu!vI'!tl77p+01AfzfyQ16fx!si/qfwfv!to5:!to%rQ5b!sb%!tr4g01GhS5!$u7$!th&_f~f9Q5ef~Q1`f}!u%&C!t>/tf|fKQ16fz!s</ufyfxO7f5f0Q3uQ11f!#Fb$!u}&:Q5e!t1&`f~!s}&D!sg/vf}f0Q5kfzfy!#hN$012Rg01IIS5w!sl%9f~f}!t_$f|f{Q!tC%fwf1!#wE55tO3S5x!#wE'KQ5xO3S5yeS5zQ5y!#wE-!t[$O2S5{!#wH$p+01F!#7u$|!#n3$5{!#wK$!s@&!u/,O2S5}!#wN@5{!se$!tp$5{O2Q5|Q!#wN2!t@-~!#wQU!te'5~!#wT@!sN$!u=/!#wZ%!tM'!#w]%p+01BO4S60Q5}Q3>p+01G!#wc,!s6&O2S61!#[T;p+01If{p+01H!#[ZHQ!w_%!tD3!t221!#[YU!#DZ\Q!$nS'2~O2S6!#M='63O7S64!#EddQ!#E_'3KO2S65!t0+6O7S67!#zfF2P!#zi$f0!tu&8O2S69!#EF$Q1qf!t'%O2S6:!#BZ-f!~V$Bf^!#Z=I!wgGp-0!#Fr/!#U\2y!s/'nQ4oO3S6;!#UL&6<!sS&!s//!#Te'O3O3!#Sz74~f3Q50!#S`$!#SE'6=!#{m`?!w^$!#P'$YO2S6>!#{R3!z%S54!sd\!#TC<6O6S6?O7S6@!#MqY!u~@6>Q4`Q!#d1`!sj&!#c~H!sS&!#cs/6A!|uDD!x=H!#OV'!%/602@O1S6B!#I=,6CO2S6D!tS,!#Oj%!#OgRi2`4__p!#F&$`!|%31qQ2L!$xh$PQ3Gf4!#rS%2Q13f3O2S6Ef6O2S6F!#eU+5!#ee15!#ee-5!#ee'S6!$O%04!#<Z,6HO2Q1qQ6HQ6C!#NeA!#N_7!s+$`f0Q12p+01B!#3{%IQ1qp+01Ap+01@O!sB$@!sG$!s<$fEfZf^fs!#N~H!#3rJ!#3l0!#aS-{O3O3S6J!#`7@2!#`$,2!#`40!#3R+K!#9VY53Q2GO7S6L!}RDd!#9@h!zr2!znL!$~h,!zJ%!yZ$M!y~,1!z621!z6/1!z6-N!sg$XQ1qf2!yv9!%#43Q6I!y=+@!y9$5!y9lQ5JQ5W!t2+C!#;7$~f^fffgfkfo!#VMI!$0Q$!$?O60Q5vf}f|!#F;&;!}+$6p+01E!}+/O!sU$O2fMf2!{|,!uj%~Q16f}!sT/Pf|f{fzf1f0g01JgS6Q!wC+!sZ$!$hQ5!}-&!}M&@Q!$jr7!}a$RQ12f~!}n&SO2S6T!sK/Q6PO2S6UQ1qQ6Pf|O2S6VO2S6WQ!$dt1|f{O4Q3!tI%f~O2O3S6XO2S6YO2!#He5!v6%F!#Gg,3S6Z!#Ht'NQ6ZO3S6[eS6\Q6[!#Ht2GO2S6]!#Ht+I!#7T$^!#Ht$6]!#Ht+I!#Ht16_!#Ht@6]!se$!u#$6]O2Q6^!#Ht7!t@&`!#HtYIO1Q6`!#HtDI!u=/!#Ht,I!#Ht0EO4S6aQ6_!{f&J!#Ht1J!yc%b!#C#>1!#C0:!#u064!$D?$6cO2O3Q!#v+$pO2S6d!#C9&!s/~!s/~!s/}!#F?/!s$]!#:d>}Q11f4O2S6ef6!#:n<!sY/!#t&%6!sc&6O2S6fO4f6!sz05O2S6g!#tE-O4O!$Dna!$D]-mO2Q2>!$Cs$!$kk+6h!#r6n2@!{j%i!#I6`!#vME!t1-!#Hz88O6S6j!#I{u9O6S6k!t#E!$-?c!$%v'6l!ub'64O7S6m!#s#Z!#wjg!#vl'6n!su,!s^@:Q4`Q!#wL+6o!#Ad$!u:z!#wI96n!#wIJ!t~&!#w>'6p!t~_!y>,6o!slE!yK:6oQ6pO7S6q!st,m!#v++!#MHTi2a4__x!%B9$ai2b4__x!#a>$bi2c4__x!$;&$!%CX$B!#Mj9!s%+2Q3Hf!zj$!%5Q&4f6!#Ad,f7O2f8O2S6s!s:,6O2S6tf:O2!#Fi+4!%'t64!$4a$4!#Az%u!$4r$!sV$8!#w816v!s?&9!tN%d!#G6-!sA'!#vt$6w!#wT2:f7!sr-Q2k!sc02YQ!%;m+lQ!%?p-!u%5!%$8$f9!#DF'!#O^=!s+A!#O|6a!s+$b!s+$c!#P67E!vJ&xQ1qfTQ3KO2fTp!#G0&Ep+01L!#aq'Ff6fFfXfafefifjfnfrOA!#J4G6QQ6TQ6Y!s/$RQ6SQ!#Dy$!#A^2!#AL3!yL$!#b9n!#7S83O6S6yO7S6z!#OZ+B!|8HBS6{!tw&2PQ14!{E%|Q3G!wa4BS6}f0Q6x!vz$faO3!v[I!vI~!vI;6yQ63!#:[,63!v'K~!v'+f1Q68!$?+'~O2S7!zm5BS71!zL$!#MB%E!#WJ$!v<LO4!yj$WQ6X!s/$UQ6V!vP~26Q!y9/D!v4I!t:&6|Q!$b_0!#Ss'!#ZC$Dp+01C!uw%Df]O3S7!#g&H!ufG!#7%&!$zgS!#`SE!#DV+73!v;+73!%-tPqQ!%Wa$Q1qQ4;f2!$a?6!#j;$C!v?%H!y8KfV!#GK%1Pp!#U1%!#Tz$O5ef@!$sz$fN!tS$Up+01B!#Rq%G!#US,74p+01Af0Q16f~!s?/5f}f|O7!uC$3fIf~f@O6O>i2d3Hle!s=$di2e4HRg!$a0$!s:%\OCfKf=O6O;i2f3Hfr!s=$fi2g2HJ!s2$g!$Po$!$Pm'1012!s/$00i2h1H!sK$hi2i3Hms!s3$i!sX'11!sX3!sS%!s+$_!s~+!sL-!$X|$i2j1e!vV$ji2k2C!z>%k!s+$hi2l2C1!s2$!$j&$!su%!%Zx$l!t{?m2C!wl%mi2n4Hok'!s4$nQ4Mf0O!#?%$mf0O1Q!$^A'4C!$^A'4CQ!$\<'4MQ4Nf5Q4Cf0O6!$uQ2d!#f-&!$[n'hQ3cfhfcfffgQ3`O5S76O!$x%$ffhQ76O2Q16fm!x@/7fff6!$\<A!$]R$Q!$V~+[!$Xo%!u-$!#>3$2If!$2'%78!s6&1!s6&9!$YS'7:Q2QQ79!sG&0Q!$d9%!s}+2!{{$!s]%;!#?>%7;!t1,3!tA%78!$Yh,KB!$WB>i2o2b!#iv$oi2p2b!%_3$p!uJ&7:!|{$o!s+$pf0Q4QQ4Rf2!uN-!s9$C!$\L'4R!u+'!sG+3\Q3mfe!v/'!$Y]'gf7!vC/2ffQ3hO2!%Kq+hf8O3O1O2!$d>+S!sj&1!#<S&!s=%T!s=&2f1!#34+S7<Q3F!sI'V!vV&=!vV'=Q3Y!vD,d!$Z`C!%q,%!tJ&7<!v2$;!s+$:!~j%i!yP/>fhf1!tb%hQ7>!#_U75iO3S7?!#Eq';Q7?O3S7@eS7AQ7@!$y[/sO2S7B!$y[%uO1O1S7C!#_@$7B!$y[%u!#_=17D!#_=@7B!sb$!tg$7BO2Q7CQ!$y[3!t:&E!#_:U!t_$7E!$y[Au!u1+!$y[&u!#_-+fqO4S7FQ7DQ3>fv!#_$,fv!w0%G!$V@9!#:}q<Q2BQ!%Bi'S7H!#:}'!#NA97HQ2G!$utJ!s+$!%l?/f0Q4;!|V&2f1!$ujBB!%Uw-qfAO3O1fpfof6!$'eH!#7r3l!#7',3_!}C$2!}49X!}{&[Q4YO1S7I!}6'J!s:$[!#7r+\!};&K!sH'LQ7K!sK$^!&'W&g01LD!$f?%7M!}FMJ!}F1fjf:!$kN$!v2'jf:O3O1Q!|h%!yh0!yY4!#Qm5!#ah$!#eU+!#eL&6cO1S7NO2!#eh,oO3S7O!#eS&7P!sc&!s/~!s/~!s/~!#eS~!#eS%!%|\&Q4=O4f4!#eI,4!sO84Q6e!#yV0!#e$D!$XAV4>!#d5,BO2S7Q!#xi&6S7R!#[<B!#d5\!t6+Q6?!#eE~!%+L'!#So:7O6!tNE!w8u!$\S'7SO6S7T!tPD!szE!#h$'S7U!#agH!xf%6!xf$V!#cr07W!#ar]!uEE!vX:7U!#crJ!t~&!#cr'7X!t~_S!#P2+W!#cr[7WQ7X!yb-!#dA:jQ7R!$2K+O!$2QV!&2E$!#cc%i2q4__p!%4@$q!#9,8!#9r$0!#:%$!#a]'PQ3Xf!%gd&Xf7O2Q!$Zw,7O3Q2W!#=~'000Q5R!#c7+7!%|U&5f8!s|0_!sY0!sJ&!#c@$7ZQ!%||+`Q2Qf=!sG&7!sk0!#bTQ!#bH<!#b<%!s+$q!$[6$oQ3x!#[J$qQ2~O2Q1qfA!#bF$rfnfAfqf6fEfNfVfWf[f_O>!#@F\!#>t,21100!#R=$!sL$m!sR%!#B6%cQ3R!#K:-ef5!#K:$g01Le!$|mdj!$LJ$ifhfmfgfffefdfcfbfa!#J-577O3S7[!#J-'6Q7[O3S7\eS7]Q7\!#J-/nO2S7^!#J-%p!#Hr$_!#J-%^!#J-%p!#J-2`!#J-A^!sb$!#J-$^O2Q7_!#J-4!t:&a!#J-VpO1Q7a!#J-Ap!u1+!#J-&p!#J-,lO4S7bQ7`Q3>fq!#J--q!#J-$c!%$Q<sfffr!%$QICf?Q!w<%!t<0!t,24fQ4gf0fj!$H4K!szE!$5&&12fl!$dR$mflfifIfQfRfVfZ!$5'I0OO!$a$=kQ4@fjQ!$d7A!$d=1!s8/[!xv%d!$B7+!s$,S7e!$dX+7e!$dX+7f!tB&O!$dX%N;S7g!$_Z7nfhfg!%Mk0KO3!|Q%O<!$_j5m!$b$>!$d+?lQ1_fk!v&9!u@$O3S7h!sH&!#qk$!u':ofifh!#U;0fO3!~X%!u'8n!$d,G!to&!%<~1!#NR$!%<{$lQ3cflfgfjfkQ7>O5O2Q3zfjf:!%<f?!$d\;nQ1_fm!v137h!s:&!u{@qfkfj!%U=0zO3fifhfg!u{8p!u{9!td5oQ1_fn!$di27h!s:&!td>1frflfkQ7?fjfifh!tV3jQ5bfq!$dS?pQ1_fo!wK3lf<!wK+pQ3cfpfkfnfoQ77!wK$40fnf>!wKE!u_1qQ1_fp!$ds27h!s:&!u_>4!%7N$Q41!%7Q$!u_3mQ5bft!$dl:!sy85!$nt%!{=0nO3!%8\$!t/3oQ!$nL+!t%%!$l42!v`2pf@!v`+tQ3cftfofrfsQ3z!%G7&y!#_A-ifrfB!voE!uA87fxfrfq!uA1qO3fpfofn!uA3rQ!$l@2Q!$e$%!$l3%f9Q7hfv!uH3sfCO2S7j!uK&wQ3cfwfrfufvQ3}O5S7kO2S7lQ16f|!uQ/mfufE!uQ@!$eZ$iQ31Q33!t7'nQ3!$ed-7hfw!ta/f0!tW&xQ3cfxfsfvfwQ40O5S7oO2S7pQ6PfvfF!vsBi2r1ppB012rQ3uQ31Q7j!tW$!#kA+!%tZ$!#k:'xQ7oO3S7qQ1UQ!t55!#jo8!t0%f>Q7ng01OP!u\'r!#lT17!%eA0wQ7kO3S7s!t:$lQ!vk2!#l'93_fDQ13O2!#ii%!t//2IQ31f0!$G6'Q2SQ2VO4S7t!sB%Q3_fFfvO2S7u!sL-T!sL&v!s:-UQ2XO4S7w!%J[0!s41!uF0zQ3cfzfufxfyQ5gO5S7xO3S7y!#nq%zQ7xO2S7zQ5pfxfH!u`D!t#'yQ3cfyftfwfxQ5nO5S7{O3S7|!{I$n!x1%!ve5!ut&7O2g01Q9S7}Q!xF5!sK'f0O!#M-$n!vp5Q3_fEfuO2Q7vQ!v/3!tJ$|!uY&yQ7{O2S7~Q75fwfG!uYC7u!x4>!t;6S8!w91|Q3cf|fwfzf{Q7iO5S81!#s%'|Q81O2S8!$Oe&B!}o-83fzfJ!wHL{Q3cf{fvfyfzQ5qO5S84O3!wE0!uy$!uo/!ym&7O2Q7}Q!xt%!xj/!sF'!w@-!sn:!zI$!sn>!sF%!sn,n0112]01020101f1O!#xG$]!sDA!ud,vQ3cfvfqftfuQ5lO5!#wu$!$Pw,g01QTS85!s1%RlS86p,2dsO1fuO3Q!s?'TPS87!s?-O4S88Q31!#C`+5XQ1IQ1I!#>x4>Q7hf{!#>x1g01V4S89fHO1f0!#<H%S8:Q2PQ!&lhH0!}@%2IQ1zQ31O1S8;Q3\Q5gfuO2S8<g01WGS8=Q31f2g01WfS8>Q5gO1S8?O3Q2IQ8;g01XFS8@Q3_fxQ13O2O1S8Ag01XdS8BQ31!sN%Q!sI&fy!sH%CQ4h!t#$Q1x!tL&DO3Q8D!|b2!sL$g01YAS8Efzg01ZXS8FO2!s@%!#4U+15!uA$1Q8CQ15Q5!%zV,Q5g!}`3VO2Q1lO4Q8DO3S8GO3!uG-\6S8HQ5gQ5EO2S8I!t9&!tN&\SS8J!tN85g!t#%2V!t#+KO3!sd1^3S8LO2S8M!sg917Q59O1S8NO2Q2U!so+OO3S8P!#7$;101!%tY0O2O9!#Km$_US8Q!#E,6!$+u$xfHO8!#E#5@!#BF6S8R!#IY'[!#Kf+!#<G/8Efw!yX%S!uV$!#<?+!xw%3\Q40fsO2S8TQ!yt%0Q8>Q40O1S8U!wN'!yG&v!yj+VQ!ye5vfw!sC%W!ye&0Q!y]>Q8EfxQ8FO2S8X!yV=WQ15Q4!&b,,Q40!yVBY!yV,Q8HQ40!yQ$!tD0!yI940!yI2!yF/xQ8L!s\;!y61O3!#8l2Z!y3@!#5u$rf0Q88g01`jS8[!#3#,fwfuQ!%}+&xfwfqO4O5S8\O6!#@C-!x>+3}frO2!x;%Q88Q8>Q3}!$Cj$!ws-u!x9&!x66ufv!x6%]!ut'8!x7CwQ!~dA]Q15Q3!$cA,Q3}!x4@!x113}!x12w!x1;3}!x1>w!x1;3}!x1B!x-A!#9|1!#9^$Q!#9r'Q8F!#9s&Q!#9n'!s;$O4S8^Q!#9oH?Q7hf|!#Qi289fI!#9j,!#9gQ{!yL,5qfvO2S8_!yO&!uC;fy!uB5fy!uA%`Q8>Q5qO1O3S8a!yj0y!#3@'b!z06yfz!sC%c!ws'`!z09S8d!#3b%!z'>cQ15Q5!&'7,Q5q!#39Ae!z-15q!#9d%f!yS,{!z1;5q!#9_3g!z4/{!z4;5q!z42S8h!z7P!#9L$Q!#9G<AfyfI!#9G7A!#Xx8!#9DBXQ!#9;-y!yU-nftO2S8i!yUCw!yU6w!yU%j!yU$n!yU%k!y70w!yU+l!yU6wfx!sC%m!w<'j!yU;n!yU&0!yU=m!wb$!%s~,Q5n!yUBo!yU2n!yU&p!xt,y!yU$S8q!xw7n!yX4r!yX/y!yX<n!#4f3S8s!#4iN!#9q+^Q!#9l0xQ8F!#9m'yfxfr!#9m$t!#9m-!#?,&!#>{&!xf=v!xf6v!xf%uQ!#?O-!#?@1!#?2%Q8u!#9z@^Q!#>6%!#<[B!#7SCJ!#7S6J!ty%vQ!#7SH@Q7hf}!#7S5J!#J?/w!#7VQ|!}#,7ifwO2S8x!w?Cz!w?6z!uD%yQ8>Q7i!#>Z3z!#>Z<zf{!|y%z!w?'y!w^C!|w<zQ15Q7!$@<,Q7i!|w@!|t17i!#>S,!#8^77i!#>K=|!|c;7i!#>K^!#7:CBfzfJ!#7:7Bf1O2S8{!#I^4|!#7@DqQ!#7@-z!vE'<!y5Cx!y56x!y5%}Q8?O3S8~!ss'A!y#1!#PD%Q8}!}QDGO3O3S90!sa'!#O+%f0Q8KO3Q!#MbO!#4b,v!#4b1yQ8J!#4b'zfyfsO4O5S91!#4b-!#:T&8iQ!#9\+!#9M&!#8o&!u+$!#7}/!#7r'vQ8rO3Q!#6fP!#3|CL!#3|6L!wO$92Q!#3|HAQ7hf~Q5\O5S93!#4#0K!#DT\}!#3|+5ufx!#Jz'!yj<{!yj6{!uA%4Q8>Q5u!#3y3{Q13O2S95!#3|7{f|O2O1S96!wK&94!#3|Z96Q15Q5!&G_,Q5u!#3|M5u!#KQ/v!t765u!#3}9!#4S75u!#3u~1Cf{fK!#3u7Cf1O2S97!#D4TMQ!#3r-!#Jc&8_Q!#Ik+!#I\&!#H~&!|^$!#H4/f!|^-!#GV'f0Q!#G&Q!~l,92!~l2zQ8L!~l+{fzft!~l%8!~l/!#6$-!#5?,!#4Y3!tv$!#\/+92Q8O!tw21!twAg01bB!#M~%g01bdS99Q1q!s8&Q12fvQ5qO2Q8_O3Q8xQ2IQ!sH&!}+%12fxQ5uO2!u4+p!%7#$IQ8;f1!}LC}!}L6}!}L%:Q8>Q7mO1O3S9;!}10}!#>J<}f~!}L%<!v3':!}L@!#5S;17Q1DO1S9=!#5[59=!tr%>!~1=<Q15Q7!$^o,Q7m!~1N7m!~1/!tt?2RO1S9?!tt7?!tt%@!tt67m!#?m:!v0@!$/D$!%JN%S9A!tD7A!tD%B!tD9!#3^=1!zl3S9C!#:R3!#9iEFQ7hp+01D!#9l%D!#9l0P!#9l[p+01C!{A&4!{ABp+01!v=6!s=&O4S9EQ8>Q5p!#9m2!sH$!{G<p!%Ap&B!{M%F!{M'E!{M@!zh?FQ15Q5!&[v,Q5p!#9sNp!zh/!z'85p!z';!y<85p!y<P!#9tRH!#W+$P!#9w7H!#W&Ji2s4Hok1!sJ$sf1Q1qQ5kfy!#5`39;O3g01cH!zA$!$Ag_D!zI$p!%Gh/F!t4$f~fNf}!%G_%<!$u@H!%c92Lf~p+01K!$>BI[fR!t6I6{Q6}Q!$wJHf1!$wLL!$z1S!&%x,5G!%b;G!&=P,VO3S9G!s6,!'CP$1qf1!#YN$9H!$Ip-!%b=&rO!$z9l!$MU+!%U0,!%TOD!%T0i4e!$P,$S9I!$f2V6MQ!%R~+2f2Q2SO!%R~G!%+4$p+01Cfafv!%R~Hf0O!%}o$si2t2Km!s2$t!$f3$2fyQ5k!}]5C!}]$d_S9Jf~Q13O2g01eAS9!&--&!s;$3Q3_!sE&O2!#76%@!$02'!sR'p!#7j&3!t40E!#7p'f1!#8':!$}L$!#8'$L!#=%A!sV$!#9Z8CO3O4!#8a[LQ15Q8!'-a,Q83!#8aCS9M!#8d+83!#8dC83!#8dO83!#8dAS9N!s71!#>lHK!#>l%I!#^X5U!#^X-9O!#>lTH!x`,4!x`;Fp!%U5$O1S9P!x`FF!x`9F!x`=S9Q!xcFPQ15Q6O!xc-6O!xcFR!xc,6O!xcD6O!xcP6O!xcDS!xc2!#>>CM!vL$fU!#>>7M!#Q7$T!#^-39U!#Q:8!#><&!~U'!'Q'%9V!~X:Q2JO1Q9MQ!zl5fm!~u$!#3H,2V!#ZD$11Q13Q1!#YgGM!{6&K!{66W!{60W!{6UJ!#Kh,4!x[D74!x[P74!x[B!xJEOf2fW!xG8O!#C_4S9X!#VX=3!&'T$!x+%11!$GY8K!yg+Gf0!%`}5M!$;N,9YO3S9Zp!#:n&!%9~%<!t<%!$I+$2O6!t79Jp+01!ya$FQ!':I3!sB$!t8/[O3!t0,p+01BO<g01edfK!#Dq'Ip!#G2&!u6&U!th2!s^$f!&}W&9!%c1+UQ9ZO3S9\eS9]Q9\!%c12NO2S9^!%c1+P!#P;$!$_g%9^!%c1+P!$_j19!$_jA9^!se$!t_%^O2Q9!$_j4!t@-!$_mV!te'9a!%c1DP!u=/!%c1,P!uE$!%c1'LO4S9bQ9`!#Ca%QO!%c10Q!w{%c!#Hl?Sp!#8y&R!#HoHS9dfYQ!wg%!tL3!t:2!uV%!$yq$!$}\+sQ!&$/'!&UY,9e!$yI720!%sJ;9f!#EyB7W!$sp_7V!'I~09g!$spI!%{[$lO2!'Kb/!$oaJS9h!yk'!{}$1!#7U$12f2Q4;O2S9i!xU$lf!#Fg=S9jf!}E,Kf7f>!#N>I8!xJH!&,jBv!xS,S9k!sE&!s//!%#n/S9l!#K@+!&,=C5!%`}[4!%36C5DQ!&,n'!${qD!&+PD!&&G,!%HXB!&g<-!$v#$S9m!$v+S!%Zc:!ya&!#?'$nQ2Pf4!&ru$!#K8$6FQ6GQ12Q6H!&gY0!s++S9o!#Mf9!&$R8!'aY$S9pQ!%P+'K!%M3$!#9j+Kf9fdfhf}O9S9q!z]G!#4#K4{!#TpN=!#Tp+H!#TpF9GQ!&7p$9HO2!#TO4If7!#TOI!|zJ!x4&!#TOO!|5-9I!%:pX!y?$Q3Xf!%DK+11!#Sk$3!s60!&$G+2Q!'tb-6EQ12f3!#TD5S9r!#TM=9p!y:+Jf9!y8$6S9s!vqGfff2OEi2u2H!sJ%up+01Ef2O6i2v3Mn!%Q,$v!#Fr8!#NK`!#HS%RQ!#J\7!#Ia8!%P^$si2w2C!'FJ$wf0O1Q2[Q9VO1!#Ie:4C!#Ie:!%~b;K!#AJ,3S9t!#BW'SQ9tO3S9ueQ9u!#BT2LO2S9v!#BT+N!#A:$w!#BT%v!#BT+N!#BT2x!#BTAv!se$!#BT$vO2Q9w!#BT7!t@&y!#BTYNO1Q9y!#BTDN!u=/!#BT,N!#BT0JO4Q9x!}c&O!#BQ1OO!'V?6!#b0=!#:,A4`!'<r+!'=T/!#4OB!#b-&15Q2!#I9,!$^/%!#4U&!$[~%!#4SB!#PH'!$WG$!'H:,O!#L<,DQ!#PW:!#OxX!#W{7H!u-%2O1S9z!#W{EH!#W{8H!#]]_zf2Q74!#WjC!#PeE!tZ$fWO8Q!#PB?T!#T[&5Q5!&XZ-9{Q1!#3$0H!vU&!#Z8Hf0!#Z&F!$#^%T!u&%D!%ZX$!tB-G!wq9Ep+01F!wq%|!wqFE!wq9E!wq`|!zX%5v!u\Fg01gB!#p\d!#Ri<!v/$!#Rn9CQ9d!#MlL!#nbT!%B\U!#4-%C!%Fc+9}!#FnC!&T-C!tAA>!'r,09~Q63!#MQFQ!#5J-3O!%xz,:!$n,$GQ70O2S:!%Rc$!'pN'f!'/O%2!%wi%!#Mf4!#6%$Lf9fhO!%i$G!#R|J6{Q6}!%mT'Kp+01J!#GG$Kfd!t9J!#NkX!#N+P!%Ci+!#KUl9n!wg-2Q!#JyHQ!#JAm!#Qs6q!s/O!'-X=!'0QF!'/u@!'/+C!x-+!',cD!x--5I!x-V!vG/:!%F|&4!%F|$5OQ!&y|&!s+%Q!%Fg,6!}<-!s;'!&{/$:3!sZ1Z!sE,VO3S:!+Ks%Q2QQ:4Q:!'G`%6tQ1qf6!&zgJ!ye>!#K#'Mp!#K+&If9fhfpfqfufyO:!y~v!#NzP8!#Nzc:2Q!#My<Q!#MbJ!%H4'p!#sX+3S:5O1flf4!'J2&!#D/&2X!#KE=!#r`,S:6O3S:7!#KH'WQ:7O3S:8eS:9Q:8!#KK2PO2S::!#KK+RO1O1S:;!#KK$::!#KK+R!#KK1:<!#KK@::!se$!u&$::O2Q:;!#KK7!t@&=!#KKYRO1Q:=!#KKDR!u=/!#KK,R!#KK0NO4S:>Q:<!z7&S!#KN1S!w+%?!#ee5!#e?,!#dpEX!#>/B!#dCJ5<!#d;W!w&'!#d8&XO3Q!#d-$2V!#d->!#=L$!#pU$f6f@O4S:@!{YG!s+$hi2x3Hn!#TI$xQ:5fk!{S6VO3Q!zl%!wQ3!w?29hQ9jQ!tNQy3Heq!tN$yf0OV!s=$sQ9{!%|_$212h!#Wgw!#VU$!#WgV!s+$wf0O1n10212]12^01021112j11128f2!%-D+212^!s^-t!%UW&212]000!s_%0!%UZ%f2O1i2z2b!%Ud$z!sk-sQ8MQ98!v2&sQ8qQ91!s4,XQ8t!s4,SQ8\O6!#{3F=Q7hfz!#{05G!#{0'S:A!$C-P7~!#Ou>f~fwfG!#yY7?f!~'$B!$>=4S:C!wV6!uWJf!uW'!u?$!sp7!so9!%0yP7zO9Q!%&[6!'iM,!w2$!%Bm/3!v'$!%E7&{Q84O!%7i&A!#9=-DfyfI!%MCG!u80!$grO82O9Q!$b50!vw6!$\2,2!$\2c3cf}fxf{f|Q5uO5!#VG?2p!$W`:bf4f1O2Q!$W]>!wL+!$^N%!wL2{!+NS$`!#3/%@Q3c!s-$fzf}f~Q7mO5O2S:EQ6Of}fM!wPF!zJ6C!$,0%A!|~14Q89fM!veZ:E!vQ>4p+01Ef}fM!vQ3mQ5bfE!$H::!u15D!u1&B!u115Q89fNO1f1!u1T1!w1&A!w1&Af{!$F~$@Q6P!xyB5p+01Ff~fN!uN3oQ5bfF!%T`9!xq'E!uC&C!xt2!x`%O!xw/D!tl&D!tj%B!s]%:D!x}%F!}a&I!}a/G!sO$fQ!%S\J!$R},7!$R}&3!vmT4Q:F!vP>8p!#ZE&BfQ!vS3rQ5bfI!%X5<!tPI5!vQ&E!vQ&E!vm$p!$B1'Q83!xEB9p!#v3&CfR!~C5;!~C$5bfJ!#8v$H!t|3!xO+I!xO&G!xO6D!+Ti$!xO'H!t|&H!tw+!#Is$Q6OO5O2Q9Y!s:$fU!~QF!vEH7!tG&G!tG&!yE%p!#a~'Q5v!vEB<p!$<3=bf>!#5b$!$<03!sv<!#m'$!tZ$fV!sv2:BQ5bfN!w7%I!sy1!w5+!$;8+!w55HfW!w5/L!ul&L!uq+!x^$KQ:G!%YE%p+01Q!|^/!sG$JfY!wGE!uT8?p+0!&G7$IfX!uT28{Q5bfQ!uT%K!uT2!%YC&P!uT&NfAQ89fZO1f=!u_6KfZ!u_/O!u_&O!uZ+!wx$NQ9[!u_-T!u_,!sI$f\!%YV@9!#FI'M!t-&!s|$!z{$Kp!$9|$!t#$J!#P&,!t=$JQ9Jf[!$M?$!$Mh'[!$Mh'!s@%S:L!'z[$\!$Mh3f]!sR&!uo&!%Qs+1Q!%Vp-_p!#Q|$!%R07:M!#hl2P!#k#/T!uK&T!vX+Rp+01SQ:JO5O3Q1Uf6!uW&Y!y9/!z{$Rfa!%RB,S:O!%RE7!zr'GQ2IQ1Gf2!%ml6=!s%7!sA+Z!%mi4!s$,S:P!%kY$:Q!'T#9!st1!%na9:R!sl&S!vP1f!#:R0!wH%2!wH0`p+01Q!wH9!wE21`f7!vn&Z!zH1Sfb!|~B!|4$n!$HH&f^!$0@$:T!xB3R!xB&!x8$!zl$!}C$QQ:6!xB'4!tR&W!tR1Pf_!%Zx/!t$3S!t$&Sp!#4n&Q!t?%!st%P!{i0!t7$5!sA&X!yS/U!s`$f`!t:-!y<+HQ:QfDQ1`f6Q!y|/!tc+5f0!tb0U!tb&U!u_+!tl$T!tG&R!tb58!sA&[!us1Tfc!t_/!$KJ-!tk'LQ:QfHQ1`f:!sj&!+PD-:Vp+01Vf0!t}0pB012R!'LV%dQ11!#638!uB$]!sg&O8!s\%f;Q13f5O6!sZ9Kp+01\!u{%13O8!t3&e!u%$Uf;!tr&!+Nd-:Wp+01W!tr0!t:&1Q13f6!+-,$:Q!uC&!uw$!sP+g01hW!#tudMfI!tf$!tY%!'NO6:WO3S:X!#`S'fQ:XO3S:YeQ:Y!#`P2_O2S:Z!#`P+!+ij$:[!#`P%Z!#`P+!+k52:\!#`PAZ!se$!#`P$ZO2Q:[!#`P7!t@&]!#`PYaO1Q:]!#`PDa!u=/!#`P,!+k3,p+01]O4Q:\!#[z%b!#`M1!+k74!$HE2d!w]$p+01c!$BvIsOD!#T~+!#L73N!#7<%:P!%~B+:P!%~B'fJ!#LO00Q5^!s:&!#H\$!'_&8!xg$p!#3`$!za-!'_36P!#H68!#W14!u14OQ:QfK!tn4e!s:&!tnC`p!#;}$!tn?!#A;2!th,!#3|'!tT&1`f=!~0&!+h--:^!t45!'c<<QQ:QfM!uH6M!uHHbp!#66$!w8BS!#LH<!t]1RQ:QfN!#^K25e!s:&!t]>1!z_$p+01\!t]?jQ5bfT!t]7!v}+SQ:QfOQ1`fA!v}&!+i+-:!y{$]!v}6!u@1TQ:QfP!u@13Q5e!s:&!u@>4p+01f!{6$!u@?mQ5bfW!u@8!t$;5p+01g!yG&!t$=oQ5bfX!t$5!v@+WQ:QfSQ1`fE!v@&h!#<%0a!v=7!'by;i!y`$!t`?rQ5bf[!t`6!#J@&ZQ:QfV!'b\$VQ1`fH!tg&!+AY,S:`!x;&!tj/f!tj$!'aZ'VfH!s]$!sP4fN!#:78`O3S:a!#:7'sQ:aO3S:beS:cQ:b!#::2lO2S:d!#::+n!#8x$e!#::%d!#::+n!#::2f!#::Ad!se$!#::$dO2Q:e!#::7!t@&g!#::YnO1Q:g!#::Dn!u=/!#::,n!#::0jO4S:hQ:f!#:=%o!#:=1o!x$%i!#:@>2!~Z$dp+020!'acI!wb%!tG3!t52!$4i2!$Zn%!#tw'!&Qt\!&P5+:j!sVD5DQ!'`f'!$B-<Q2!'T_'3O2S:k!,W0$!'`I%f0!v5~!v5I!u`JD!u`H!uU+!'P2$!uU7S:l!uX~!uX7!&W]F!'^J'!&UO@a!v&N!xd%2!,4}$Q2S!v2>!v/~!v/Z!&W@'!#}iC5DQ!+0-'!v/HV!v/&V!$1=%!y;9m!v2\!''YW!$?Z+6!$:@CS:nQ11Q69!'Y//!'7A':1O!$Zn/S:o!#Bs$jp!$|<$!ue5!ub61!'W?;!#</$!+[r-:pp+01e!#=@11!#_1&!&zy-:q!sm$O2fuf2fY!#QQ$g!#<?/Qf1f0Q!'W@1g!'W@9gO!'W@&g!'9x'S:rQ!'Vv$:k!xc'~O2S:sO2S:t!sB-q!|0'S:uO2S:vQ!'W0$7tQ7tO3S:wO2S:xO!'Vs<!+\^-:yO3S:z!#>2'vQ:zO3S:{eS:|Q:{!#>22oO2S:}!#>2'2!#\N%~!#>2%}!#>2'21!#>21;0!#>2A}!se$!#>2$}O2Q:~!#>26!t@&;1!#>2X!te$;1!#>2C21!u=/!#>2+!tM$!#>2,mO4S;2Q;0!|k%22!#>2022!w+$;3!|}0:nQ!{F'mp!$EV%!{FG6QQ:tQ:x!s/$kQ:sQ!wj%!tO3!t=2!#5HB:j!#40;:k!#3p7;4!tl5S;5!t]i!#6hE!'yt'!u/=s!#9&H!':h$:vQ:w!vt'uQ;5Q1ig01img01jSO2S;6O4Q1i!|v%O2!'UU&PQ!}m%!}W%!}A/!#dn&!#@S&!s:2!~e'!#e'C!$fR$O2e!'6E%!#3}/O5eg01k9S;7!}r%13fGO4f@O>!{]$di2{3HRt!s3${!s+$\OCO;i2|4Hfr!s>%|i2}3HJ!s3%}f1!'3V:!sF$hi2~4Hms!sT%~!sT'!'5O:i302!tM%30!t$+!'5U3!wP$ji314Hok!{p$31i323HGa!s3$2fdf5!'4^$31i332_H!s2$3!t{Bni342E1!sR$4!$f[&:TO!&HT/Q:MQ!#lK8g01kU!#aGdGfCp+01Xp!#g>$f7!#N86UO3S;8!#7+'`Q;8O3S;9eS;:Q;9!#7+2YO2S;;!#N8+!&\N$;<!#7+$;;!#N8+[!#7+2=!#7+@;;!se$!tp$;;O2Q;<!#N87!t@&>!#7+X!te$;>!#N8D[!u=/!#N8,[!#7+0WO4S;?Q;=!#@q%\!#7+01\!#7+$@!#aR?^p!#lb&]!#aRImQ!wd%!tI3!t71p!'06;!$KWD!$[@E!${tDL!$[b`CQ5D!,x=,66!${n&!$M5W0Q6:Q2PQ6E!'}|'qQ!'}|$Q1qf!#OK&!#D;'!s+/!$t_4!#A}$WQ2~!#ZK$Wfff7fjfs!$?d%!#8LBF!#dO=H!#fZ&R!#fZ,R!#fZ+D!#fZ5D!#bHGYp!#rY'g01llS;!$H?%g01mIS;B!sF&O2S;!%KN$n_S;D!va&;CO3!#eB5H!#g+WIQ:SfE!#db5E!u@HZp!#x+'Q!u;'Q!u6%SfbO2S;EO3Q!u1,E!u175bfK!#i=>!$0W,!t{$!#zQ3Q3_fb!tB$!&S/91`f9!#F{%\!#`l0Ufd!$@VG!vW4KQ:SfG!vW6G!vWH\!tK,!vW3UfdO2S;F!vW0F!vW7!$0d4!#hV6LQ:SfH!#hV5H!#hVG!#w^%e!tx6VfeO2S;G!tx0G!tx5jQ!$1c2!#hq,MQ:SfI!xC9f!~2$!xC==Q!#m8%fh!$:~J!ux'NQ:S!#qU23Q5e!#qUD4p!#oe'!tE$!v43YfhO2S;H!v40H!v45m!#p-5Q!#ie?ap+01Zfi!tC6ZfiO2S;I!tC0I!tC5oQ5bfR!#j-=QQ:SfM!wU9jp+01[!wU=AQ!#mh%fl!wUF!#jb;!#o`$fk!u]6\fkO2S;J!u]0J!u]5rQ5bfU!#k'=TQ:SfP!#k'$P!ud9mp+01^O2S;K!$3E7;LQ1`fD!#3^%g!#3^0`fo!$6:@5!+OF$2I!$w]%^fm!$59$!v68:p!#pV'fn!v6080!v&/80O3O!'C5$]f1Q;Kg01o<!t-+O6!t,99p+01e!sM&!w=1L!w10L!w1$9Jfn!tZ$!$7d-!s8&3Q3_!sD+!$7e$o!v/$!$7g1pp+01a!$7i:!&cs8!$/A-g!$/A%gp!#wa&!u6$fQ:_O5O3S;MQ1UfIQ!#[-%ftQ!&bPA!v78?p!#pO'fs!v70!$5B'!y07N!vS0N!vS$!|o'@Q5efW!$6653!|e;KQ:y!ua$!#OH$!$5\B}!s+$!$5b+q!v@$O3S;O!vc3e!vc&!vY$`p!}2'd!{:&!,cy,!vr%PQ1UfG!sD&!,<v-;Q!sc$frQ1!&eT-!vrR7v!vV/7v!vV$2PQ!x:7!t4'!$SP,5e!,tz$JQ:!uj$ffu!t]/5f!%':0i!us&ip!$+G&!yb$h!uU&f!us3RQ1Uf!$@`&!+eH-;S!s^$fw!te/!#w,&Df[fMp+020!t:$fx!sK+fSf4!#`2:2!&[T,O3S;T!#P%'xQ;TO3S;UeS;VQ;U!#P%12!t_$W!#`/+3!#Ng$X!#P%%W!#`/+3!#P%2Y!#P%AW!se$!#P%$WO2Q;X!#`/7!t@&Z!#`/Y3O1Q;Z!#`/D3!u=/!#`/,3!#P%0oO4S;[Q;Y!#]#%4!#`/14!x1%\!#w;?6!y>'25!%StI;]Q!we%!tJ3!t821!#k@W!'s%,!+W}Nqf0!,ni&!+We2!$VO$C!#bgHS;^!uT=!#tY6S;_!v,J!#t\|!+S<H4b!#t\TT!#qS%T!#t\P!v`=m!sTO!#h#9op!%D3$!tYGS;`!#pJB2!#32,S;ap+01jfy!#5G+!#pI+2!,{',!si$O2S;bfzf2f^fPp+01lf{!#5[+Vf1f0Q;7Q2IQ95Q4C!~O'PQ7JQ7LQ7IQ!'^X'3f2O!'^X$!z|%Q7Mf0!#a6'00!']M7S;c!sz&7L!{U$!']P%S;df0f|!~i$!#7+94!#7+0e!#7+'|Q;eO3S;feS;gQ;f!#7+25O2S;h!#7++7!#5j$i!#7+%h!#7++7!#7+2j!#7+A!s%$!#7+%hO2Q;i!#7+7!t@&k!#7+Y7O1Q;k!#7+D7!u=/!#7+,7!#7+/23O4S;lQ;j!zz&8!#7+1!yn&m!#^v1!#^y~!+-/?G!%\3D!,6z,9}!#^OSB!%6]3:0Q5KQ!#^X$5O2Q5N!#^BF!s+$!%Z\'2!#y+%;n!%:=%CQ3!%Z\$23!s5$fSp!$^$&PO7!~zGO!%:p$hO4S;o!}@&4CQ95O3S;p!'xn&CQ!'w=$!#{E-n!#{E9n!#{E'n!#{E%S;qO2S;!#{H&!sP$f}O2S;sQ12f}!uK&tO2S;uQ!#{Q2TO2S;vO2S;wQ!#q6%vQ!'-H'!$W1,}!tL&S;x!#q/DS;y!#q2&!#Me$!$RS$p!#~Z$1Q2PQ!u#%!+m4$!tJ4Q3_!#7/$n!#S68!t'0R!,[}/!t%+;q!t%38!s^1]!$#Y2m!w::mO2S;z!w=&m!vn&{O2S;|!#Vs$;|!t937vO3S;!wL$~O2Q!#5=$!}z3!}h1!#9v,!z-%P!#zwL;|Q;~!s/$zQ;{!t=I!%Bi&;n!t@-!+7EH!t-I~Q!+5>/23!|Z-!t8J!#yW$;wQ;}!#yW%;v!tL=!#|G6Q!#ys-v!#ys'!#V5$m!xL&g01o]!s2%1O6f|f:O6Q3_f|!$;I$<0!%-?,1!#<t3O5e!#7d$f{O2S<1f3!#y8&!s+$!#y1'pB013!#vO$!#v{B}!s+$ni352E!zk$35!#w%&;OO!|N%!#P]%!#PK0!'61'!#PKRw!#PK/w!#PK@!t4%!#PKE!t]&5f1Q!#Oh&!#OV0!sp&!#OV@UQ2XfSf4Q;]Q;^Q!#G5~!#G5Ic!#G5Hc!#G5T!-Id$Q2U!#G5i!$<k~!$<k,?!$<kH?!$<kTX!v/&X!$<k=!v/7!#Hc>!#HQ0!zB$;Q!#H58!z:$!#H5%oQ!#=J4!#9b%!#<G4UO2S<2O2S<3!#8e&wQ!#;]3!#I1$3_f|!#49%S<4Q4CQ;cQ;df0!#<d%!#H1;5!#H1/<5!#H1'}Q<5O3S<6eS<7Q<6!#H126O2S<8!#H1+8O1O1S<!-Ol%<8!#H1+8!#H11<!-OoA<8!se$!u#$<8O2Q<9!#H17!t@&;!#H1Y8O1Q<;!#H1D8!u=/!#H1,8!#H104O4S<<Q<:!|L&9!#H119O1O2S<=!#H14!%yh0!s%'!%R5%!+&d32OQ7NO1O1O2Q!+&X+<>!sW&!s/~!s/~!s/~!s/~!s/~!s/~!s/2!&,$/!s$~!s$B!#9I+!+-X36ef6Q6f!+lv:!+-M%!,at&6g!+mQ-!+lUi5!+lM+4!,5VJ!%gb\!+P$'O6S<?!%PYC!#So]!+l3]!#=jE!u>+Q!+lBz!+'%$!+l2+!+2K]V!xE+!+1;8:O6!&4JF!x{n3@!+1=0<@O6S<!-`G`!sz%!uc+S<!,bf+!+mQ_!teE!ux:<B!+0],!+l|_<@!uA0!slC!+l],<?O!+l]3O!+/VX!-1?$!+lG0B!+/Z=!#A;&3If!+k>+1!+PE$!%g'&5LQ!#],$9!$,w%Vf!+Fl&!sU$:!+jB6:O2f=O!sz,7!%r>0!s<&8f<O3!+k@'!sA&!+lU,=!sY/!/#v16w!-~x,QQ2jQ2i!t=+:f;!sa-!s+b!%h\6!+kl;!s+$q!#_x'5!+0O%!s3$!+oK%<C!+ar&!,K1$<D!sP$p!$l,%2;!#t#'4!sL$f8fA!+lO$Hp!$E:&Up!$>G&Zp!$ES&bOC!#JxF!#`a+!#`^+<4!&+B$!#`[:o!#\G9o!#`['o!$\z'!yD$TQ2PQ!#JW-!#]Q6!#KA-!sR/7wO3S<EO2S<FO2Q!#Iv$!#F[2!#FI0!#\j-!vT$Q!#\jMuQ<F!s/$sQ;t!t=I!#\j&!x&$!%~Q$!+caI!t-H!}_4!#RW2!#@46!+GZ-!#@9>4Q4=!#@#F!,+nD!#?J\!,{-'!+@\-!#?GZ!u6E!+oq$!#78A@!sU0!#7-_B!x/3!+|&'1f4!#6[112Q16f!#Rg,f4O2Q6!/1T&6sQ12f!#3N$!#4Y]Bf0Q<C!|,'!#3j+!#3e-G!|G%!%vFG!#c_$<3Q<E!#c_%<!}`>!#c_Cw!#c_';x!#c2,!#c?=UQ2XO5eQ!#c5np!#c/'!%j+;@!%n~$!%j--212}!$;|%|!st%!$^EB!s+$!$^=Cp!$^7G!u0-4!u0@I!%l60!#d''BQ89f[O1f>!$@W5:L!#pR/[p!$#=$!%H]H!$ot&U!$@k0Nf]!$:#'S<G!$:&8e!tnC!%Q_$Lf[O2Q!sk<!ua$ZO;i364Hfr!}S$3!$aA$2!wkCi373HC!sY%7!sSE84Hms!sT%8!xHCi392m!sR%9!xN?!sR%:2R!sR%:!sR=i3;3ARMpB213;!ul$!%~i$nQ7jQ7rO6O;i3<4Hfr!|3$3!&gN$u!uME=4Hms!sZ%=!uME>2R!sR%>!zuCi3?5Hcas!wi$3?!t{&!+sa2!xE&5!{10ji3@2s!sn$3@i3A3IHn!s3$!,-V$R!sr&3jQ3wO6!y^+bQ1_faQ3s!ys$`f`fef_!-{h&O7g020?!s;1!+I</eO2S<H!#bO$fg!#a2$I!#bL%H!+I<%g!#bI2J!#bIAH!sb$!#bI$HO2Q<I!#bI3!t:'K!#bFU!t_$<K!#bC@fg!u1+!#b=%!-{X$!#b:$fcO4S<LQ<JQ3>fh!#b4,fh!#b1$M!$;B;fjf]fi!$;9BQ!t+0!su1!&7W0!-=B+!&5WE!-:zC!-7qD!-6,D!-5^D!'2E,9~!#?<[!#?605KQ5MQ5QQ5TQ5U!wW$!z3%f5!#>bY!$d;$fc!+L3$dfcf`f@fHfIfMfQ!+L3BO9!#=9%ni3B3R1'!~`$Bi3C2R!#<m$C!#3n>212hi3D3Bc!#:d$Di3E2Bk!s2$E!#4ODF2Bc!sR$F!sREG3Bpl!sS$G!t`EH3Bc!#zY$Hi3I3Bc!uB%I!t5EJ3Bc!s3$3J!sSEK3Bm!uo%K!#626!sS1L3Bmx!sS$L!sS?!u7%M4Hmc'pB213M!sg$G!s+$!,,Y$I!s+$!,-2$K!s+$!/_PS!s+$!t$%!/_C%i3N2I!$v\$!s8%9f0O!s`%9o").
Qed.
End Level.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition send_tree_safe : Prop := OK ds 0 (-1) (L 0) 0 (fst cnts0) (snd cnts0).

Lemma PURE0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_5.FXG.Walk.PURE ds.
Proof.
  pose proof HBR0 as HB. destruct HB as (_ & _ & Hlens & _ & Hplen & _).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.PURE. split; [exact Hbinv|]. split; [intros; reflexivity|]. split; [intros; reflexivity|].
  split; [exact Hplen | exact Hlens].
Qed.

Lemma send_tree_SL : send_tree ds t mc = SL ds 0 (-1) (L 0) 0 (fst cnts0) (snd cnts0).
Proof.
  unfold send_tree, SL, SendTree6u_1.cnts0. cbv zeta. replace (mc + 1 - 0) with (mc + 1) by lia.
  destruct (L 0 =? 0); reflexivity.
Qed.

(* [comment removed for export] *)
Lemma frame_keep : forall m1 m2 a v,
  agree_out GI m1 m2 -> cell s6u_segs m1 a 8 v -> SP <= a -> a + 8 <= sp -> cell s6u_segs m2 a 8 v.
Proof.
  intros m1 m2 a v Hag Hc Ha1 Ha2.
  pose proof Hfr112 as (Hsp' & _ & _ & HfS & HfP). unfold dsl_SIZE in HfS.
  pose proof HLb as (HS' & HPB' & _). unfold dsl_SIZE in HS'.
  apply (cell_agree_out s6u_segs GI m1 m2 a 8 v Hag); [| lia | cbn; lia | exact Hc].
  unfold SendTree6u_1.GI. apply disj_franges_cons; [cbn; lia|]. apply disj_franges_cons; [cbn; lia|]. apply disj_franges_nil.
Qed.

Lemma mapped_keep : forall m1 m2,
  agree_out GI m1 m2 -> mapped m1 SP 112 -> mapped m2 SP 112.
Proof.
  intros m1 m2 Hag Hm x Hx.
  pose proof Hfr112 as (Hsp' & _ & _ & HfS & HfP). unfold dsl_SIZE in HfS.
  pose proof HLb as (HS' & HPB' & _). unfold dsl_SIZE in HS'.
  rewrite (Hag x).
  - exact (Hm x Hx).
  - unfold SendTree6u_1.GI. intros [H|[H|H]]; cbn in H; [lia | lia | exact H].
Qed.

Theorem send_tree_run : forall regs,
  getr regs 10 = zw S -> getr regs 11 = zw T -> getr regs 12 = zw mc -> getr regs 2 = zw sp -> getr regs 1 = ra ->
  send_tree_safe ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_send_tree) : word) mem s6u_rom) (mkst R ra m' s6u_rom)
    /\ BRm m' (send_tree ds t mc)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_5.FXG.Walk.PURE (send_tree ds t mc)
    /\ getr R 2 = getr regs 2
    /\ (forall r : reg, reg_in r ST_CLOB = false -> getr R r = getr regs r).
Proof.
  intros regs P10 P11 P12 P2 P1 Hsafe.
  pose proof PURE0 as HP0. pose proof Hmc as Hmc'.
  destruct (pro_blk _ _ _ _ _ _ _ _ _ _ _ HH regs P10 P11 P12 P2 P1 HP0) as (R1 & m1 & Hms1 & HC1 & HH1 & HF1 & HM1 & Hfr1).
  pose proof (L_facts 0 ltac:(lia)) as [R0 R0']. specialize (R0' ltac:(lia)).
  assert (HB0 : BND (-1) (L 0) 0 (fst cnts0) (snd cnts0)).
  { unfold BND, cnts, SendTree6u_1.cnts0. destruct (Z.eqb_spec (L 0) 0); cbn [fst snd]; [repeat split; lia|].
    replace (L 0 =? -1) with false by (symmetry; apply Z.eqb_neq; lia). repeat split; lia. }
  destruct (level m1 (Datatypes.S (Z.to_nat (mc + 1))) 0 ltac:(lia) ltac:(lia) R1 m1 ds (-1) (L 0) 0 (fst cnts0) (snd cnts0)
              HC1 HH1 ltac:(lia) HB0 eq_refl Hsafe) as (R2 & m2 & Hms2 & HC2 & K2 & Hfr2).
  rewrite <- send_tree_SL in HC2.
  pose proof HC2 as (HB2 & HPU2 & HAG2).
  destruct HF1 as (C0 & C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & U).
  rewrite P1 in C0, U.
  assert (HF2 : FRAME m2 [bv_unsigned ra; bv_unsigned (getr regs 8); bv_unsigned (getr regs 9); bv_unsigned (getr regs 18);
                          bv_unsigned (getr regs 19); bv_unsigned (getr regs 20); bv_unsigned (getr regs 21);
                          bv_unsigned (getr regs 22); bv_unsigned (getr regs 23); bv_unsigned (getr regs 24);
                          bv_unsigned (getr regs 25); bv_unsigned (getr regs 26); bv_unsigned (getr regs 27)]).
  { unfold SendTree6u_1.FRAME. repeat (split; [apply (frame_keep m1 m2 _ _ HAG2); [assumption | lia | lia]|]). exact U. }
  destruct (exit_blk _ _ _ _ _ _ _ _ _ _ _ HH R2 m2 _ _ _ _ _ _ _ _ _ _ _ _ K2 HF2 (mapped_keep m1 m2 HAG2 HM1))
    as (R3 & Hms3 & E8 & E9 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & E25 & E26 & E27 & E2 & E1 & Hfr3).
  exists R3, m2. split.
  { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2 | exact Hms3]. }
  split; [exact HB2|]. split; [exact HPU2|].
  split; [rewrite E2, P2; reflexivity|].
  apply (frame_fix R3 regs 1%bv); [rewrite E1, P1; reflexivity|].
  apply (frame_fix R3 regs 2%bv); [rewrite E2, P2; reflexivity|].
  apply (frame_fix R3 regs 8%bv); [rewrite E8; apply zw_u|].
  apply (frame_fix R3 regs 9%bv); [rewrite E9; apply zw_u|].
  apply (frame_fix R3 regs 18%bv); [rewrite E18; apply zw_u|].
  apply (frame_fix R3 regs 19%bv); [rewrite E19; apply zw_u|].
  apply (frame_fix R3 regs 20%bv); [rewrite E20; apply zw_u|].
  apply (frame_fix R3 regs 21%bv); [rewrite E21; apply zw_u|].
  apply (frame_fix R3 regs 22%bv); [rewrite E22; apply zw_u|].
  apply (frame_fix R3 regs 23%bv); [rewrite E23; apply zw_u|].
  apply (frame_fix R3 regs 24%bv); [rewrite E24; apply zw_u|].
  apply (frame_fix R3 regs 25%bv); [rewrite E25; apply zw_u|].
  apply (frame_fix R3 regs 26%bv); [rewrite E26; apply zw_u|].
  apply (frame_fix R3 regs 27%bv); [rewrite E27; apply zw_u|].
  intros r Hr. rewrite (Hfr3 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr2 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  apply Hfr1. eapply reg_in_sub; [|exact Hr]; reflexivity.
Qed.

End Walk.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
End FXG.
