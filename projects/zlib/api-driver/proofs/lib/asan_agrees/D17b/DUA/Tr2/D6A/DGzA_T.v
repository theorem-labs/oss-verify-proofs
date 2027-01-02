(*                     (claim              ; planner                WRITTEN             ): D17b/DUA/Tr2/D6A/DGzA_T.v,
   the r2 port of         /       D17b/D6A/DGzA_T.v (md5             , replay-free by grep -c) through           's
   relabel_a1 + repath_a1 and my w9_fix pass, then the DGzA family's chain (         's              steps 3-5):
                 's               +               (RETARGET of the DKF image range and the image-shadow range to AddrA
   names / shadow_of; shadow_num before lia in acc_by and the FRis closers),          's                  (PROOF ONLY:
   keep_arith before Z.div_mod_to_equations) and                    (PROOF ONLY: disjunction-free lia first in gzsc /
   kit_side / in_zrf). Every other line is the relabelled 11-15 text.
   SPEED PASS (                 , PROOF ONLY,     ): lia_k (keep_arith first, the original lia as fallback) in the
   SLOW sentences at lines 912, 922, 925, 931, 932, 939, 961, 962 of the published edition (16 lias, each closing its own subgoal). *)
(* reloc14 e4c703a3c40a54d0a4de68444122cbf0 *)
(* unit-d            (ASan deflate() G3a, EXTRA_STATE;           /       ): the copy loop. [ltrip_run] one trip from
   the loop head (+0x236c) to the join after its inline flush_pending (+0x25d0): DGzA_K's set-up, DGzA_B's
   __asan_memcpy, the header crc (DGzA_L, DGzA_B, DGzA_M.l3_blk) or none (DGzA_M.l2_skip0), DGzA_P's flush_pending
   instance; [loop_run] the loop against D6U/Defl6x_3.extra_loopm at beg = 0 (U's Defl6x_3.ex_loop), leaving at the
   final copy (+0x14dc) or at the shared last_flush := -1 (+0x1480), with DGzA_N's tail. [trip_facts] the model's
   trip. On DGzA_1's kit and the EXTRA head (                     ). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2 RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate DeflateGz LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a DS6a DKBase6a TreesRod6a TreesApi6a TrApi6a DeflBlkApi6a DeflKit6a ShadowE1 ShadowSym Callee6a CalleeF6a CalleeFk6a DeflKitA6a TrSmallApiF6a DeflKitF6a DeflStgA DeflChainA_M DeflPreA DKitDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmt Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CkNullF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require DeflateSetters.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflApiF6a DGzA_R0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflPremA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DGzA_9 DGzA_B DGzA_J DGzA_K DGzA_L DGzA_M DGzA_N DGzA_P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CkStmtF6a DeflFinA FlushPendF6a DeflIfpA FrameHeapA DeflBlkApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CkZF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Defl6x_2 Defl6x_3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require DeflateSetters.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DGzA_1 DGzA_2.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_DGzA_T () := KReplay.lz_vm "#$]&I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z!sD/!sf24list00C<9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr23D6A8DeflStgA7SPLD144C56Stdlib6ZArith6BinInt1Z2le!sB<3sub!vt>Z!vOI1!ug25Logic2or00!tH=add!sC<6of_natC!wN<length!tE83and!w%i9DeflKit6a<region_facts!x+p9DEFL_FR6a!vH=pow!wj@1!xi>tC9!t|T2E18DSLayout8p_window!tm=mulC:!t3T8ZlibSpec6zmodel<DeflateState9ds_w_size!u5b6p_prev!slehead!u\s<ds_hash!u_g=p_pending_buf!txs>ds_lit_buf!w[istrm!slZZ!sl'zp_out!uas:cs_out_rev!t%s7ds!uo%!y^scs_avail!v-$!vta5zp_in!tpf6ZIface7arr_len!ujs8cs_input!#87p5dsh_K!szg:!sz&A6a6dka_fr!s|whiC;!s|a7!xf%A:HIGHMEM_LO!#8924Znat5Nat2Z9is_nonnegC4!sK&9micromega9SatDivModCZ_div!sP&!sW'!#97;div!sC<>pow_po!tD'!#>074True!#?Q=:pow!sf&K!#Bx@2I!uL5:ZM!s1';!t#%!w+$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB!sr76VarMap1t03!sD@2!sD@1I!sD?!wF75Tauto8GFormula08I!vmC7!sQ'0C!su;5eKind!#IJ<uni!t\?4kind!vD8!t|35!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!x38!sp24!sIE!zR=!va%!t~F7K!#NXB2!skE3!ukI5!y#<8B!w%&!sH6!|T-CZ!sT$Checker_soundK!#M?7eq!#MY3!v;-bool!#RZ-!sF8!#NA9eq!{?8!tt-=!tt0!sR6!}$&4find!#?CX6MemRel@cell_write_othe!#;Wg6Segs6a8s6a_segs!|QF3!sJF6C8!tjT7CatExec6wbytes!vJY:SymEx2Expr2zwI!#Alq=d!s3%_state!#WO=3nat!#SKr2DI!v2Y7BitsLib2BR!t`rFd!swrRZ!#Riw!#T0$!#KUup!#LUyhea!#33`4cell!sh`5cells!#L8qge!#Mwb;zsl_scalars!sqb9zsl!#Lsl!x2$BlkApi6a:zsl_outA6a!|0q6RZmisc!s{q3CST!uyt5rod6a!zA`9!s7$_o!#Q\r3GDo!tg`6mappedC!#dn7not!|Dm3arr!#fE;3app!#A-<prod00!u^`:in_frangesC!#mu?;bv_unsigne!#4f`7!t='!#gKjFinA?!u=,_appA!#Dt8or!#Nj3!s@,2!xZ88eq_trans!sD86eq_sym!v-`>cell_!{n+!#E|75False!#?Ur7out_!|7Y6Common7RunDraw:atop_!wF$!ssV3Lib8RunConst4ATOP!#KFH1!w>`<disj!{b,!|r:7nat_indC4ELinuxProcessSemantics5Riscv7Prelude5bvmap!#]]q4AF!#9Zh!#pa'5FRMSD!syp4SPL!sxq!#w\$76!#LrgDGzA_95EXSP0!sws2!swmJ!sw$L!#MqU8PropExec4getrK!#~hC!#5^8!#a^$1!#FnrCds!#q2-!#r+$!#I|ugz!#t3i8GzHeader9gzh_extra!#YNC!vTW!xu&6U!{\$6x_22SI!#qfs!wD,!t%wgzindex!#h&;4lan!wZp=!wZ+_len!#Zt9x00I!#8lT4LibA5ExecF7mstepsF00!}D`mks!#FYg!#Zd%7s6a_romC>!#3yjT3FXG4Walk:exA_res_pc!{1g3;!wj&oopmK!#FB@1!uF~s_st!t,w<!vM+os!#RQY9!#]a$Tac6reg_in!tvw8EXL_CLOB!#dNA2!#4nhHI!#zgvadler!t#s>!#:50!#F8VD6S@DeflSlow6_1_free6wf_lbs!#Ulqdsh_wf!#hL5;ZifyClasses7rew_if!sMC5mkrel!#L^8iff_refl!siEapp!#HvC!#w2%5!sOK7!sOK!#p\>3Pol!#@o-!$7w5!#qfE5!#DVm:land65535A!$=$<modulo!sF<=mod_pos_bound!#Qc;ind_r!#i+<sum!$>q>ltb!|tf9!|t&Lz=flush!#?e]!#9M47ex_trip!#Nq;4negb!uY=eqbK!v=@2!#Zzl6wrap32!t>A!#;Cw9ltrip_run!#Zu@4BvWf!tOxTRIP_CLOB!#=rw!uT$!$D[$!$0Z<8inj_succ!$0YBmod!$0Y1!#[4:in!$Gz<7sub_0_r!#<7g9fp_count!#wW6!$,`:3!tIh8fp_keeps!u`<8eqb_spec!#3o;7reflect00!v+iSI_flush!#TlmN5l4_go!swrp!z',!vT&:!s,%_dec;Z_lt_le_d!vY46Specif7sum!$$]$!zA85proj2!#9:<ltb_lt!$%z9x!#UL93and!#_3W!#ME,=!#ME%!#d[%!#`#^?!s7$_out!ss_!#H&+:!#H&$_sub!vWAge!#:?g@!#Lf,_stop!yxn6l4_ret!$&~E7!uBh<!#:_$_small!sxh=!v</S".
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word)
          (sp : Z) (RNG : footprint) (K : Z).
(*                     the library path written out (CkZF6a is required below; see DGzA_8) *)
Variable AHEAPa : ABase.alayout -> footprint -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.astate ->
  list ABase.ablock -> (word -> option byte) -> Prop.
Variables (L : ABase.alayout) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.astate) (LB : list ABase.ablock).
Local Abbreviation strm := (p_strm p).
Local Abbreviation SP := (sp - 336).
Hypothesis HA : DKHA ROM mem S p zp ds flush ra sp K DEFL_FR6a.
Hypothesis HF : DKF RNG K S sp p zp ds.
(* the heap at any memory that agrees with deflate()'s entry memory outside its regions and keeps its cells (from
   the heap at entry by FrameHeapA.aheap_frame_a: every ZRF range is a client range) *)
Hypothesis HKM : forall m', agree_out (ZRF K S sp p zp ds) mem m' -> (forall x, mem x <> None -> m' x <> None) ->
  AHEAPa L RNG st LB m'.
(* the callees: crc32(0, Z_NULL, 0) (       's, asked       ), flush_pending's (FlushPendF6a); the instance's ROM keeps
   the memory invariant *)
Hypothesis CRCNF : crc32_null_run6aF.
Hypothesis TFBITS : tr_flush_bits_run6aF.
Hypothesis AMEMCPY : asan_memcpy_run6aFk.
Hypothesis HROMI : forall m, ROM m -> Mem.mem_inv s6a_segs m.
(* the window under deflate()'s frame holds flush_pending's 96 bytes and __asan_memcpy's 4096 (and crc32's 144) *)
Hypothesis HKW : DEFL_FR6a + 96 + 4096 <= K.
Let HH : DKH ROM mem S p zp ds flush ra sp K DEFL_FR6a := dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Let HL : ZRH6a K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Local Abbreviation DI := (DeflKit6a.DI ROM mem S p zp ds sp K DEFL_FR6a).
Local Abbreviation AF := (AF6a S p zp ds sp K DEFL_FR6a).
Local Abbreviation STMT := (dstg_stmtA ROM mem S p zp ds flush sp RNG K AHEAPa L st LB).
Local Abbreviation DREG := (dregA S p flush sp).

Let FRf : rng RNG (sp - K) K := ltac:(eapply FRfD; eassumption).
Let FRi : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) := ltac:(eapply FRiD; eassumption).
Let FRs : rng RNG S 5968 := ltac:(eapply FRsD; eassumption).
Let FRp : rng RNG (p_pending_buf p) (ds_lit_bufsize ds * 4) := ltac:(eapply FRpD; eassumption).
Let FRz : rng RNG strm 112 := ltac:(eapply FRzD; eassumption).
Let FRsd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1) :=
  ltac:(eapply FRsdD; eassumption).
Let FRpd : rng RNG (p_pending_buf p / 2 ^ 3 + 2147450880)
             ((p_pending_buf p + ds_lit_bufsize ds * 4 - 1) / 2 ^ 3 - p_pending_buf p / 2 ^ 3 + 1) :=
  ltac:(eapply FRpdD; eassumption).
Let FRzd : rng RNG (strm / 2 ^ 3 + 2147450880) ((strm + 112 - 1) / 2 ^ 3 - strm / 2 ^ 3 + 1) :=
  ltac:(eapply FRzdD; eassumption).
Let FRis : rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo) := ltac:(eapply FRisD; eassumption).

(*             (    , proof only): keep only the Z-arithmetic facts before a whole-context Z.div_mod_to_equations
   (w55 Ltac profile: 72 percent of InitBlk6a's run-320 sentence was that tactic generalizing every division in the
   context). The 11-15 tactics stay as the fallback of each first [..]. *)
Local Ltac is_arithZ T :=
  lazymatch T with
  | ?A /\ ?B => is_arithZ A; is_arithZ B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac keep_arith :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_arithZ T then fail else clear H
         end.
Local Ltac div_lia0 :=
  first [ (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           keep_arith; Z.div_mod_to_equations; lia)
        | (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           Z.div_mod_to_equations; lia) ].
(* r2: FRis's bounds are shadow_of terms over AddrA numerals; computed before lia (11-15 had literals) *)
Local Ltac shadow_num :=
  repeat match goal with |- context [shadow_of ?x] =>
    let v := eval vm_compute in (shadow_of x) in change (shadow_of x) with v end.
Local Ltac acc_by H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | shadow_num; lia].
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [p_strm p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRzd); [reflexivity | lia | div_lia0]
      | context [p_pending_buf p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRpd); [reflexivity | lia | div_lia0]
      | context [S] => eapply (rng_acc_litZ _ _ _ _ _ _ FRsd); [reflexivity | lia | div_lia0]
      | _ => eapply (rng_acc_litZ _ _ _ _ _ _ FRis); [reflexivity | lia | shadow_num; div_lia0]
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by FRf
      | context [p_strm p] => acc_by FRz
      | context [p_pending_buf p] => acc_by FRp
      | context [S] => acc_by FRs
      | _ => first [acc_by FRi | acc_by FRis]
      end
  end.

(* a spill read whose value is a shadow address: its bound goes through the division (       's DflA6a_1) *)
Local Ltac spill_rd :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      match goal with
      | H : rdn sg m (zw a) n = Some (Z_to_le_bytes n _) |- _ =>
          eapply symex_read_le; [exact H |];
          rewrite Z.mod_small; [reflexivity |];
          repeat match goal with H' : context [_ / 2 ^ 3] |- _ => clear H' end;
          change (2 ^ 3) with 8; Z.div_mod_to_equations; lia
      end
  end.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE in H.

(* a disjointness between two of deflate()'s regions (the frame, the state, the pending buffer, the stream): the
   regions' pairwise apartness, brought in only here (each is a disjunction, and lia splits on all of them) *)
Local Ltac apart_close :=
  lazymatch goal with |- _ \/ _ => idtac end;
  let A01 := fresh "A" in let A05 := fresh "A" in let A06 := fresh "A" in
  let A15 := fresh "A" in let A16 := fresh "A" in let A56 := fresh "A" in
  apartF 0%nat 1%nat A01; apartF 0%nat 5%nat A05; apartF 0%nat 6%nat A06;
  apartF 1%nat 5%nat A15; apartF 1%nat 6%nat A16; apartF 5%nat 6%nat A56; lia.

Local Ltac side_closer :=
  try solve [ assumption
            | first [ lia
                    | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia);
                      rewrite ?Z.mod_small by lia; lia ]
            | change (2 ^ 3) with 8 in *; zcond_close
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | match goal with H : getr ?rs ?r = ?w |- getr ?rs ?r = ?w => exact H end
            | symex_read_auto
            | sh_rd
            | rewrite Z.mod_small by lia; sh_rd
            | symex_sok_auto
            | symex_store_auto
            | intros; first [apply Z.mod_pos_bound; lia | lia]
            | first [ (keep_arith; change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia)
                    | (change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia) ]
            | symexF_acc
            | spill_rd
            | apart_close ].

Local Ltac run_gen pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dgVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in dgCA in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs C fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

(* a register at the run's end: kept from the entry, or the run's value *)
Local Ltac reg1 HR Hfr :=
  first [ lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].

(* the registers at an entry, one In fact each *)
Local Ltac dreg_at HREG r v H := pose proof (HREG r v ltac:(cbn [dreg_of app In]; tauto)) as H.

(* the frame cells across the run's frame stores *)
Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [reflexivity | lia | cbn; lia]
                | apply cell_write_same_eqD; [reflexivity | first [reflexivity | lia] | lia | cbn; lia]
                | apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_same_eqD; [lia | first [reflexivity | lia] | lia | cbn; lia]
                | lazymatch goal with HB0 : 0 <= sp - 336, HB1 : sp - 336 + 336 <= 2 ^ 64 |- _ =>
                    first [ apply cell_wo_offD; [ | vm_compute; reflexivity | exact HB0 | exact HB1]
                          | apply cell_wo_off0D; [ | vm_compute; reflexivity | exact HB0 | exact HB1] ] end ]);
  try assumption.

(* a model fact about the pending count across the header's setters *)
(*     (2) (         , proof only): disjunction-free lia first, every 11-15 branch kept after it *)
Local Ltac lia_k := first [ (keep_arith; lia) | lia ].
Local Ltac lia_nd0 := repeat match goal with H : _ \/ _ |- _ => clear H end; lia.
Local Ltac lia_nd := first [ lia_nd0 | lia ].
Local Ltac gzsc :=
  first [ reflexivity | (rewrite ?DeflateSetters.pending_put_byte, ?DeflateSetters.pending_set_strm, ?DeflateSetters.pending_set_status; lia_nd0) | lia
        | rewrite ?DeflateSetters.pending_put_byte, ?DeflateSetters.pending_set_strm, ?DeflateSetters.pending_set_status;
          lia
        | vm_compute; reflexivity ].

(* a store's range inside ZRF (the state, the pending buffer, the stream) *)
Local Ltac in_zrf :=
  let x := fresh "x" in let Hx := fresh "Hx" in
  intros x Hx; unfold ZRF, ds6_SIZE, zsl_SIZE; cbn [in_franges]; rewrite ?length_Z_to_le_bytes in Hx; cbn in Hx; lia_nd.

(* the side goals of a kit lemma, by shape: the Section's hypotheses, the walk's own fact, the arithmetic *)
Local Ltac kit_side :=
  lazymatch goal with
  | |- DKHA _ _ _ _ _ _ _ _ _ _ _ => exact HA
  | |- DKF _ _ _ _ _ _ _ => exact HF
  | |- DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ => idtac
  | |- AF6a _ _ _ _ _ _ _ _ => idtac
  | |- FRMSD _ _ _ /\ _ => idtac
  | |- SPLD144 _ _ _ => idtac
  | |- forall x, _ <= x < _ -> in_franges _ x => in_zrf
  | |- _ <= _ \/ _ <= _ => rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia_nd
  | |- _ => first [ (rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia_nd0) | gzsc | (rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia) ]
  end.

(* DI, AF and the frame cells across a chain of stores outside the frame *)
Local Ltac af_chain := repeat (eapply AF_wbytes_ZD; kit_side).
Local Ltac fr_chain := repeat (eapply frame_keep3D; kit_side).

(* the frame, the state, the pending buffer and the stream pairwise apart *)
Local Ltac aparts :=
  let A01 := fresh "A01" in let A05 := fresh "A05" in let A06 := fresh "A06" in
  let A15 := fresh "A15" in let A16 := fresh "A16" in let A56 := fresh "A56" in
  apartF 0%nat 1%nat A01; apartF 0%nat 5%nat A05; apartF 0%nat 6%nat A06;
  apartF 1%nat 5%nat A15; apartF 1%nat 6%nat A16; apartF 5%nat 6%nat A56.

(** * The record (deflate()'s call premises over its entry memory) *)
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.runConstT}.
Variables (G E N C : Z) (gzh : gz_header).
Hypothesis HGX : gzx_cellsA mem G E N C gzh.
Hypothesis HGA : gzx_apartA S p zp ds sp K L G E N C gzh.
Hypothesis HGS : DeflPremA.gzx_shA mem RNG G E N C gzh.

Let FRg : rng RNG G 80 := ltac:(pose proof HGS as ((_ & _ & H & _) & _); exact H).
Let FRgd : rng RNG (G / 2 ^ 3 + 2147450880) ((G + 80 - 1) / 2 ^ 3 - G / 2 ^ 3 + 1) :=
  ltac:(pose proof HGS as ((_ & _ & _ & H) & _); pose proof HGX as (G0 & _);
        exact (wsr_divK RNG G 80 ltac:(lia) ltac:(lia) H)).

Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [p_strm p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRzd); [reflexivity | lia | div_lia0]
      | context [p_pending_buf p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRpd); [reflexivity | lia | div_lia0]
      | context [G] => eapply (rng_acc_litZ _ _ _ _ _ _ FRgd); [reflexivity | lia | div_lia0]
      | context [S] => eapply (rng_acc_litZ _ _ _ _ _ _ FRsd); [reflexivity | lia | div_lia0]
      | _ => eapply (rng_acc_litZ _ _ _ _ _ _ FRis); [reflexivity | lia | shadow_num; div_lia0]
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by FRf
      | context [p_strm p] => acc_by FRz
      | context [p_pending_buf p] => acc_by FRp
      | context [G] => acc_by FRg
      | context [S] => acc_by FRs
      | _ => first [acc_by FRi | acc_by FRis]
      end
  end.

(* the last-resort apartness closer, with the record's hull apart from the regions (from a 12 <= PBL in context) *)
Local Ltac apart_closeB :=
  lazymatch goal with |- _ \/ _ => idtac end;
  (* one apartness fact at a time: lia splits each disjunction it is given *)
  first [ pose proof (DGS_lG _ _ _ _ _ _ _ _ _ _ _ _ HGA); lia
        | match goal with H : 12 <= ds_lit_bufsize ds * 4 |- _ =>
            pose proof (DGP_lG _ _ _ _ _ _ _ _ _ _ _ _ HGA ltac:(lia)); lia end
        | pose proof (DGZ_lG _ _ _ _ _ _ _ _ _ _ _ _ HGA); lia
        | pose proof (DGF_lG _ _ _ _ _ _ _ _ _ _ _ _ HGA
                        ltac:(pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA); unfold DEFL_FR6a in *; lia)); lia
        | let A := fresh "A" in apartF 1%nat 5%nat A; lia
        | let A := fresh "A" in apartF 0%nat 1%nat A; lia
        | let A := fresh "A" in apartF 0%nat 5%nat A; lia
        | let A := fresh "A" in apartF 0%nat 6%nat A; lia
        | let A := fresh "A" in apartF 1%nat 6%nat A; lia
        | let A := fresh "A" in apartF 5%nat 6%nat A; lia
        | aparts; lia ].

Local Ltac side_closerB :=
  try solve [ assumption
            | first [ lia
                    | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia);
                      rewrite ?Z.mod_small by lia; lia ]
            | change (2 ^ 3) with 8 in *; zcond_close
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | match goal with H : getr ?rs ?r = ?w |- getr ?rs ?r = ?w => exact H end
            | symex_read_auto
            | sh_rd
            | rewrite Z.mod_small by lia; sh_rd
            | symex_sok_auto
            | symex_store_auto
            | intros; first [apply Z.mod_pos_bound; lia | lia]
            | first [ (keep_arith; change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia)
                    | (change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia) ]
            | symexF_acc
            | spill_rd
            | div_lia0
            | apart_closeB ].

(* the record is the stream's: gzhead = G at deflate()'s entry *)
Hypothesis HGd : ds_gzhead ds = G.

(* the EXTRA walks' stops: NAME's body, the final copy, the trip's pending test, the loop's re-entry, its head and
   exit, the shared Z_OK return, the epilogue, and the three callees *)
Definition dgCC : cfg :=
  CFG [] [] [EVar 1%nat]
      [(addr! (AddrA.f_deflate + 0x1620)); (addr! (AddrA.f_deflate + 0x14dc)); (addr! (AddrA.f_deflate + 0x1468));
       (addr! (AddrA.f_deflate + 0x1330)); (addr! (AddrA.f_deflate + 0x2484)); (addr! (AddrA.f_deflate + 0x259c));
       (addr! (AddrA.f_deflate + 0x22d8)); (addr! (AddrA.f_deflate + 0x236c)); (addr! (AddrA.f_deflate + 0x147c));
       (addr! (AddrA.f_deflate + 0x29f0)); (addr! (AddrA.f_deflate + 0x23c4)); (addr! (AddrA.f_deflate + 0x2444));
       AddrA.f___asan_memcpy; AddrA.f_crc32; AddrA.f__tr_flush_bits] [].

Local Ltac run_genC pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dgVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in dgCC in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs C fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closerB
  end.

(* the record's cells and its 80-byte shadow at a stage memory m, opened *)
Local Ltac open_rec HDI m1 m Y :=
  let DA := fresh "DA" in
  assert (DA : forall o (w : nat), In (o, Z.of_nat w) gzx_rcellsA ->
                 disj_franges (ZRF K S sp p zp ds) (G + o) (Z.of_nat w))
    by (intros o w Hin; eapply disj_zrf_of_gzxD; pose proof HGA as (AG & _); exact (AG o (Z.of_nat w) Hin));
  let SG := fresh "SG" in let WG := fresh "WG" in
  pose proof HGS as ((SG & WG & _ & _) & _);
  let WG1 := fresh "WG1" in
  assert (WG1 : G + 80 <= 2 ^ 47) by (destruct WG as (WG' & _); unfold amem_rng, SHB, HIGHMEM_LO in WG'; lia);
  apply (shz_mD ROM mem S p zp ds flush ra sp K HA m1 m Y) in SG; [| exact HDI | lia | lia | exact WG1];
  apply shz_shz0D in SG; [| rewrite Zplus_mod; match goal with H : G mod 8 = 0 |- _ => rewrite H end; reflexivity
                         | lia | lia];
  clear WG.

(** * Spills into deflate()'s own frame. zlib 1.4 (                  , a14.dis +0x10fc .. +0x2108): the EXTRA, NAME
    and COMMENT code keeps its temporaries at SP + 24 .. 88 and SP + 128 .. 144 (COMMENT also reuses SP + 144);
    SP + 32 (S + 76) and SP + 152 (S + 56) of SPLD176 are kept, so the window is [SP, SP + 32) U [SP + 40, SP + 96)
    U [SP + 128, SP + 152): the saved registers and the spill cells stay *)
Lemma frame_spillD : forall m (regs0 : bvmap 5 word) (a : Z) bs,
  FRMSD sp m regs0 /\ SPLD S p flush sp m /\ SPLD176 S sp m ->
  SP <= a ->
  (a + Z.of_nat (length bs) <= SP + 32 \/ (SP + 40 <= a /\ a + Z.of_nat (length bs) <= SP + 96)
   \/ (SP + 128 <= a /\ a + Z.of_nat (length bs) <= SP + 152)) ->
  FRMSD sp (wbytes m (zw a) bs) regs0 /\ SPLD S p flush sp (wbytes m (zw a) bs) /\ SPLD176 S sp (wbytes m (zw a) bs).
Proof.
  intros m regs0 a bs (HFRM & HSPL & H176) Ha0 Ha1.
  assert (HB : 336 <= sp < 2 ^ 63).
  { pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _).
    pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
    pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. unfold HIGHMEM_LO, DEFL_FR6a in *. lia. }
  (* one 8-byte frame cell at SP + k, k a saved-register or spill slot, across a store into the spill area *)
  assert (KEEP : forall (k v : Z) m', cell s6a_segs m' (sp - DEFL_FR6a + k) 8 v ->
                   (k = 32 \/ 96 <= k <= 120 \/ 152 <= k <= 328) ->
                   cell s6a_segs (wbytes m' (zw a) bs) (sp - DEFL_FR6a + k) 8 v).
  { clear - HB Ha0 Ha1. intros k v m' Hc Hk. unfold DEFL_FR6a in *.
    apply cell_write_other; [exact Hc | lia | cbn; lia | lia | lia | cbn; lia]. }
  unfold FRMSD, SPLD, SPLD176 in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  repeat match goal with |- _ /\ _ => split end;
    (apply KEEP; [eassumption | lia]).
Qed.

(* zlib 1.4: strm + 24 at SP + 144 (SPLD144) across the spills that miss it (EXTRA's and NAME's; COMMENT's reuse of
   SP + 144 at +0x1b40 is outside this window) *)
Lemma frame144_spillD : forall m (a : Z) bs,
  SPLD144 p sp m -> SP <= a ->
  (a + Z.of_nat (length bs) <= SP + 32 \/ (SP + 40 <= a /\ a + Z.of_nat (length bs) <= SP + 96)
   \/ (SP + 128 <= a /\ a + Z.of_nat (length bs) <= SP + 144)) ->
  SPLD144 p sp (wbytes m (zw a) bs).
Proof.
  ltac2:(KReplay.run1z (kr_t_DGzA_T ()) [] "#$2Qp%1p%2p%3p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15!s2%6O1S17O1S18O1g002;Q10Q11Q!sG'9O1pB1000g002]S1:g003;S1;Q19!sX$3[S1<p,1pp,2spf2O3g0050S1=g005LS1>!s?$g005iS1?!te26GS1@!s4$!s+%!tq&AO1S1BO1!s$,S1CO2S1Df2O!s^$lS1EQ!t2$7FS1Ff3g007cS1Gg008CS1HQ19f2O2O1O2S1IQ1FQ1DQ1?Q!ui%JO2O2Q1Eg008cS1KQ1=!sI-!tn%!tN$S1L!si%Mf3O2!sM$I!sP4!s%+@!u8+N!s,%O!u4'PO2!tA%!t95!wE$Q!t4%R!t4D@Q14!v71SO2S1T!t-%!v;$9>p,3ROMp,3memp,1S!wf&zpp,2dsp,5flushp,2ra!wd$p,1Kg00:YS1Up,2HHO<!tx$KQ1=p,1K!sK$!tg$!x;'<0S1V!tk'!uj&W!s6$@!s%1!sB&X!t|'YO1S1ZO2S1[O2O2S1\!t8+g00<MS1]p,!uJ%^!vI%p,1S!u}7!s+/@Q1A!t-%_!v;/!s$&2S1`Q!t>%!t;%g00<kS1aQ1]g00=GS1bp,1pO1!wC&FQ!s7'g00>OS1cQ1Wg00>l!v_$!sy%dO2!s{0!s`$]g00@FS1e!sv3!s7&Q!s]=ALS1f!s]3!s7&Q!tP'BR!tP+!sn;CoS1g!sn'S1h!sq'g!sq+g00E<!sn&!vx$4!sv%S1i!sy9F[S1j!sy,k!sy'!s:&!wd4X!wC1l!s|9GaS1m!zU$!uh/!s8'!s3$GQ1HQ1:g00Hgg00JBS1n!uw'1O2!wf$KZQ!s;1!v60!t:&M7S1o!t:-a!t,$!s8'g00N<!t6%ON!st:!s$1S1p!t/&\Q1p!t8'C!|7&S1qQ1!|i%!sd$S1rO2S1sf0!sV%g00Pg!}[WQ!}V1=Q1]Q1U!v[&Up,1KO!~b%R;!t,^AO<!v@$!sw&g00SQ!suc!~?&TgQ!#8`%!t{'!#3[&Q1VQ!#3I+_O1S1tO1S1uO2S1v!uM&V:S1w!y&$9f;O2S1xO1!u}'GQ1xO1!sM%_S1y!z]-!t$/!#4?%zO2S1{O2S1|Q!{7&]Q!s7%}!yL+WPS1~!sn-{O2O2!#;V$!s+%S20Q1y!|j-{O2S21Q1hQ!sm'Q1~!sF1!sh32g00WmS23!ts$ZO2S24!wE$]Q1WO2S25!so'Z!zx&]!yk$!sl16!sK'!sY$7g00XUS28g00Y1S29!t&%f1O3pB0000i202HapB0120S2:Q27Q28!si'!t'/!sF$;Q!tl&zO2S2<Q!ta,z!ta,{!ta3=!s|&!tL&z!tL,!tF'>!tF'}!t>1?!t>'uO2!t;-u!t;,v!t;1!t81u!t83!uU1v!uU1!x/$>Q1l!y8$3O1O2S2@!x9&A!s[&2@O2!xA0!sH&!uj3BQ1y!#:O$!se$CQ1^!s]/!sA+!s^3D!tT'i!tT/E!sm&F!tT'E!tT3E!st8G!st'`!st/H!st&I!st'H!st3H!st8J!uJ%G!se&!#3~%p,1G!sf1!sJ+!sg3L!t]'F!sI%!#8|$L!#6_$!tp/M!t1&N!tp'M!tp3M!t/8OQ1:!#7e$YUS2Pg00Z5S2Qg00ZaS2Rg00[MS2S!sI%\6S2T!s1&_S2UQ!s%$g00]>S2V!~|$2WO1S2XO2Q!s[$Q!sV$!sN$V!u%$!s6&VO2O3S2YO3g00]]S2ZO2g00^IS2[Q2QO1O3Q1;!s0$g00^iS2\!tF%_GS2]Q1:f2O2S2^f1g00_eS2_Q1:O1O4g00`CS2`!s5$g00`aS2ag00aES2b!s;'b0S2cg00bOS2dQ2dg00boS2eg00cOS2fQ!sQ&Q2cQ!sG$Q!sB$d3S2g!sB;WS2h!tq%eBS2i!vu$!#Fe4!s%A@!s%R!sh5Q!#>}+S2j!#?2,!s$ZS2k!w_$eeS2lg00fLS2m!u]%foS2n!u]$3O2S2oQ!s4&2!zR+pO3!wW$gRS2qO7Q!v[9Q!vV$Q2oQ!t0$h2S2r!s7$!vb%WO2S2sQ11Q1tO1O3O4Q2qO7O7g00hUS2tQ2dO1Q2a!t&9!tA>g00i7S2u!t;$u!tA-CO2S2v!s4'PO2S2wO3!s6'?Q2jO1S2xO2O3Q2lQ2p!tb&Q!t[+f!t[TQ2v!sr$o!sr&S2y!vNCg00iZS2zQ!vN&!vC%YO1O3S2{!sn+|O7O8O8g00jA!sv,eO2S2}g00jcf0f2g00kUg00koS2~g00lOS30!xh$loQ!s8$mIf0f2O2Q30O3dg00n5!v,$]f!w[$S31i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$!t$%:!#C/%2kQ1>f0f!#E%%=f0Q!#@d$Q1!#Fv$FQ1C!wn$Q2xO2f!#F>,C!s3%af!#Ea$S3!#5V1pB1124!s+$5f0!#Nn'f@p,3HKWO4i267__arith!u+$6i278__sat145!s8$7i28!s8'6!s8$8i29!s8'7!s8$9i2:!s8'8!s8$:i2;!s8'9!s8$;i2<!s8&50!s8$<i2=!s8'1!s8$=i2>!s8'2!s8$>i2?!s8'3!s8$?i2@!s8'4!s8$@i2A!s8'!u&%Ai2B!s8'!u&%Bi2C!s8'!u&%Ci2D!s8'!u&%Di2E4cstr!s4$EQ1sei2F3HHI!s7$Fi2G3HFK!s3$Gi2H3HKF!s3$Hi2I2_H!xI$Ii2J3Hsp!s3$Jf1f0O2n20110!s#$12!s/&i2K1H!sd$KQ1sg00nTg00obf6Q1TQ!#9q&!s%'!#ML,S33!#Mw3OO1O2f5f4f3Q!#G''4O2S34O1S3!#A\'GQ!s7%6O2S37Q1|Q20Q21Q22Q24Q26Q2:Q2;Q2<Q2=Q2>Q2?Q2AQ2BQ2CQ2DQ2FQ2GQ2IQ2JQ2KQ2LQ2NQ2Op-0!}V$!#:w$!#:u&Q!#:e$1O2S38Q!#:O%!#4u;!#3W9yg0116S39!sE7f3O6S3:!#4F-!#3W?!#55$]O2S3;Q2l!#5j&m!#3t$Q2vO3S3<!sN'SO2S3=O3S3>!#79&8Q2}Q3!zi%!s+%!zc%3!~A'L4__p!~O%L!v4&!}_+0O2f!#R&&]!x0$>f1Q1CO2!t:&?!#ER/!}k%Lf0Q1r!}j%>O!{g%!{7%!{'%!zw%!|o%:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$EQ35Q!xzc3!#M[&7O1S3@O2S3A!#Hk+3@!#Hk+VQ1W!s7$S3B!#C113C!#Hy/3@!#J333D!#H|/!sh0!sF$E!zUF!zK\3:Q2|!z'L!yr$3>!#<C+15O1S3F!#<C'!#:r'8O3S3G!yzJ!yr2f1Q1af0!#W|'=Q1FQ3?Q3FO2!v>3!yh-q!#8T%!yhxC!s+$D!s+$E!#:a&TQ1GQ3!#An$3H!ti$e!z8g!x]41:Q2PQ2QQ2R!#Hp0WO2Q2YO3Q2ZO2S3I!y/'O3S3J!#4c+\!sS$!#H<$f!s6+^f2!s;'O4O4!#4}Z!#AVE!#E:$AO2S3K!#BU&!#5U94O6!zM/!#DOT!#5R%3KQ2v!zT&o!#Cq3!sf?!#6F%!s['O8!z}H5!{'1!#5z,1!#@l&=Q1>f2Q1C!#63-f!#@k=!#6+3Cf>f@O!#>M$!#60~!#60X3AQ3CQ3DQ!#4a3!s%%!v7'!{3'3I!s/,3JO3!#PL+!z`'!zv02!#<k%3O2S3LO4f1!z|,!#5TZ!zB95O6S3M!y|B!{:%NO2S3NQ2zQ!#I3'!z}Dg011ZS3O!{AV!#=s$oQ2pO3S3P!#>/23N!#>/%Q!#7I&JO2S3R!#N?'Q!tD;!v>P6O6S3S!|TB!tk-3QQ2w!#Ok,!t=R7O6S3T!t=P3=!t=-!wY1!slE!#:V,!~YIi2M4__x!s:%M!~g%i2N4__p!#M1$Ni2O4__p!sH%!{x71Kf3Q32O2Q1!#9U%f1f2O2S3U!#B5%3!#RA$3VQ!#wt'Q1Kf5Q1=Q!sK%3VQ!#vv,f6!s@1SO!#l;'!t/&2!|Y%WQ!#@D2!#423M!#48$!s+$N!s+$Of0!sl$RfE!sv&M!s0%!#<t$!#o0&9fDO2O1fEf@fAO!#4U$!#=/~!#<kr!#4g3!#J,2!#<8&1Q3L!#45D!~R^p!#3x&!#lA%2O3S3X!{[-<Q!~F^!#5CA!t72!~'IS!szG!#KN'S3Y!}`2!u9:3TQ!sQ$!#='L!}H&!}@%!}8=E!|>,1>f0!|}&Z!|}13!|c-Z!|}04!s@1!|}0E!}C&WQ3?O2!#F?5!|uCFQ1TQ3FO2fC!|}&R!s0+M!s0%!}#'B!}#$!#w@$f?O!|v%!#>kr!vK&Hf5!#3T'5Q36O2Q!$&x$eO=Q!$/M,g012>f6g013@f5O1f4O3O3ei2P2H!sy%Pi2Q3Ha!#Pu$Qi2R3Ha!#M8$Ri2S4H14!x@%Si2T2bs!s2$Ti2U1!#r2$Ui2V1m!s1$Vo").
Qed.

(** * DI across a store of s->pending / s->gzindex (DGzA_7's gzindex store, restated for the EXTRA files) *)
Lemma DI_st_pendingD : forall m1 m X v a, DI m1 m X -> a = S + 40 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 v)) (set_pending X v).
Proof. intros m1 m X v a HDI Ea. exact (DI_st_pending _ _ _ _ _ _ _ _ _ _ _ HH m1 m X v a HDI Ea). Qed.

Lemma dsl_upd_gzindexE : forall m' S' p' ds' v,
  dsl_scalars s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc m' S' p' ds' ->
  0 <= S' -> S' + dsl_SIZE <= 2 ^ 64 ->
  dsl_scalars s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc
    (wbytes m' (zw (S' + 64)) (Z_to_le_bytes 8 v)) S' p' (set_gzindex ds' v).
Proof.
  intros m' S' p' ds' v H HS0 HS1.
  exact (fields_write_field s6a_segs m' S' _ _ dsl_SIZE 8 64 8%nat v H eq_refl
           ltac:(vm_compute; reflexivity) dsl_layout_within HS0 HS1).
Qed.

Local Abbreviation BRmE := (BR s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc
                               (DeflKit6a.Fd S p zp ds sp K) mem S p (ds_lit_bufsize ds * 4)).
Local Ltac other9E A := apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia); exact A.
Local Ltac scalar_headE UPD :=
  intros m s v HB; pose proof HB as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9);
  pose proof (BRH_d _ _ _ _ _ _ _ _ _ _ _ HH) as (HS & HPB & Hdisj & _); unfold BitsLib.BR, ds6_SIZE, dsl_SIZE in *;
  split; [apply UPD; unfold ds6_SIZE, dsl_SIZE; try lia; exact B1|];
  split; [unfold ds6a_arrays in *; apply arrays_write_gap; rewrite ?length_Z_to_le_bytes; unfold dsl_SIZE; try (cbn; lia); exact B2|];
  split; [exact B3|];
  split; [dsred; other9E B4|];
  split; [dsred; exact B5|];
  split; [apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try (cbn; lia);
          [exact B6 | intros x Hx; apply (HFS_d S p zp ds sp K); cbn in Hx; unfold ds6_SIZE, dsl_SIZE; lia]|];
  split; [apply mapped_wbytes; exact B7|]; split; [apply mapped_wbytes; exact B8|];
  intros x Hx; apply wbytes_grows; exact (B9 x Hx).

Lemma BR_st_gzindexE : forall m s v, BRmE m s -> BRmE (wbytes m (zw (S + 64)) (Z_to_le_bytes 8 v)) (set_gzindex s v).
Proof. scalar_headE dsl_upd_gzindexE. Qed.

Lemma DI_st_gzindexE : forall m1 m X v a, DI m1 m X -> a = S + 64 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 v)) (set_gzindex X v).
Proof.
  intros m1 m X v a HDI Ea; subst a; destruct HDI as (HB & HR & HS3); split;
  [ apply BR_st_gzindexE; exact HB
  | split; [ dsred; eapply (RZ_st_S _ _ _ _ _ _ _ _ _ _ _ HH); [exact HR | exact HB | lia | rewrite length_Z_to_le_bytes; lia]
           | dsred; exact HS3 ] ].
Qed.

(* DI across a run's stores, outermost first, chosen by the store's address (no backtracking: a mismatch fails at
   once): the state fields by their setters, deflate()'s frame by DI_st_topD (which moves the base memory with it;
   the goal's base memory is an evar) *)
Local Ltac di_peel HDI :=
  lazymatch goal with
  | |- DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ (wbytes _ (zw ?a) _) _ =>
      lazymatch a with
      | context [sp] =>
          eapply DI_st_topD; [exact HA | di_peel HDI | unfold DEFL_FR6a; lia
                             | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia ]
      | S + 8 => eapply DI_st_statusD; [exact HA | di_peel HDI | reflexivity]
      | S + 40 => eapply DI_st_pendingD; [di_peel HDI | reflexivity]
      | S + 64 => eapply DI_st_gzindexE; [di_peel HDI | reflexivity]
      | S + 76 => eapply DI_st_last_flushD; [exact HA | di_peel HDI | reflexivity]
      | p_strm p + 96 => eapply DI_st_adlerD; [exact HA | di_peel HDI | reflexivity | first [assumption | lia]]
      end
  | |- _ => exact HDI
  end.

(* the base memory's moves stay inside deflate()'s frame *)
Local Ltac ag_peel :=
  repeat (apply agree_out_wbytes;
          [| lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia
           | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat];
             unfold DEFL_FR6a; lia]);
  apply agree_out_refl.

(* AF across the stores: the state / strm / buffers (AF_wbytes_ZD) and deflate()'s frame (AF_wbytes_topD) *)
Local Ltac af_peel HAF :=
  repeat first [ (eapply AF_wbytes_ZD; kit_side)
               | (eapply AF_wbytes_topD; [exact HA | | unfold DEFL_FR6a; lia
                                          | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia]) ];
  exact HAF.

(* the frame cells across the stores: outside the frame (frame_keep3D), or a spill (frame_spillD) *)
Local Ltac fr_peel HFR :=
  repeat first [ (eapply frame_keep3D; kit_side)
               | (apply frame_spillD; [| lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia]) ];
  exact HFR.

Local Ltac splits_and := repeat match goal with |- _ /\ _ => split end.

(* a spill cell (SP + k in the spill area) across a store outside the stack window or into another slot *)
Lemma spill_keepD : forall m (k v b : Z) bs,
  cell s6a_segs m (sp - 336 + k) 8 v -> 0 <= k -> k + 8 <= 160 -> 0 <= b -> b + Z.of_nat (length bs) <= 2 ^ 64 ->
  (b + Z.of_nat (length bs) <= sp - K \/ sp <= b \/ b + Z.of_nat (length bs) <= sp - 336 + k \/ sp - 336 + k + 8 <= b) ->
  cell s6a_segs (wbytes m (zw b) bs) (sp - 336 + k) 8 v.
Proof.
  intros m k v b bs Hc Hk0 Hk1 Hb0 Hb1 Hd.
  assert (HB : 336 < K /\ K <= sp /\ sp <= 2 ^ 47).
  { pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _).
    pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
    clear - Hsp HFK HHI. unfold DEFL_FR6a, HIGHMEM_LO in *. lia. }
  clear - Hc Hk0 Hk1 Hb0 Hb1 Hd HB.
  apply cell_write_other; [exact Hc | lia | cbn; lia | lia | lia | cbn; lia].
Qed.

(* a spill cell across a run's stores, outermost first: the store at its address, or one apart from it; every
   arithmetic side goal on the one fact SAP alone (in a stage's full context lia crawls: 40 such goals took over
   400 s); at the bottom, the folded cell of the same address and value *)
Local Ltac sp_peel SAP :=
  repeat (lazymatch goal with
          | |- cell _ (wbytes _ (zw _) _) _ _ _ =>
              first [ apply cell_write_same_at; [reflexivity | clear - SAP; lia | cbn; clear - SAP; lia]
                    | apply cell_write_same_eqD;
                      [reflexivity | first [reflexivity | clear - SAP; lia] | clear - SAP; lia | cbn; clear - SAP; lia]
                    | apply cell_write_same_eqD;
                      [clear - SAP; lia | first [reflexivity | clear - SAP; lia] | clear - SAP; lia | cbn; clear - SAP; lia]
                    | apply spill_keepD;
                      [ | clear - SAP; lia | clear - SAP; lia | clear - SAP; lia
                      | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat length]; clear - SAP; lia
                      | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat length]; clear - SAP; lia ] ]
          end);
  try lazymatch goal with |- cell _ ?m ?a _ ?v => match goal with H : cell _ m a _ v |- _ => exact H end end.

(* SAP: the frame against the state and the stream *)
Local Ltac mk_sap SAP Hsp HS Hstrm HHI HFK :=
  let A01 := fresh "A01" in let A06 := fresh "A06" in
  apartF 0%nat 1%nat A01; apartF 0%nat 6%nat A06;
  assert (SAP : 336 < K /\ K <= sp /\ sp <= 2 ^ 47 /\ 0 <= S /\ S + 5968 <= 2 ^ 63
                /\ 0 <= p_strm p /\ p_strm p + 112 <= 2 ^ 63
                /\ (S + 5968 <= sp - K \/ sp - K + K <= S) /\ (p_strm p + 112 <= sp - K \/ sp - K + K <= p_strm p))
    by (clear - Hsp HS Hstrm HHI HFK A01 A06; unfold DEFL_FR6a, HIGHMEM_LO in *; lia);
  clear A01 A06.
Local Abbreviation EXSP0 := (DGzA_9.EXSP0 S sp).
Local Abbreviation EXSP1 := (DGzA_9.EXSP1 S sp).
Local Abbreviation EXSP2 := (DGzA_9.EXSP2 S p sp).
Local Abbreviation EXSPL := (DGzA_J.EXSPL S p sp).
Hypothesis CRCF : CkStmtF6a.crc32_run6aF.
(* zlib 1.4: HCRC_UPDATE calls crc32_z (            's              ) *)
Hypothesis CRCZF : CkZF6a.crc32_z_run6aF.
(* the loop's inline flush_pending (DGzA_P.ifp_extLA) takes these, as        's stages do *)
Variable CI : list (Z * Z).
Hypothesis HFRAME : FrameHeapA.aheap_frame_a AHEAPa CI.
Hypothesis HATOP : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.ATOP + 4096 + K <= sp.
Hypothesis HLIVE : DeflBlkApiF6a.lz_live LB S p zp ds.

(* the pieces at this Section *)
Local Abbreviation l1_blkS := (DGzA_K.l1_blk ROM mem S p zp ds flush ra sp RNG K L HA HF HKW G E N C gzh HGX HGA HGS).
Local Abbreviation call_mcxES :=
  (DGzA_B.call_mcxE ROM mem S p zp ds flush ra sp RNG K L HA HF AMEMCPY HKW G E N C gzh HGX HGA HGS).
Local Abbreviation call_crcBDS := (DGzA_B.call_crcBD ROM mem S p zp ds flush ra sp RNG K HA HF HROMI HKW G CRCZF).
Local Abbreviation l2_crcS := (DGzA_L.l2_crc ROM mem S p zp ds flush ra sp RNG K L HA HF HKW G E N C gzh HGX HGA HGS).
Local Abbreviation l2_skip0S :=
  (DGzA_M.l2_skip0 ROM mem S p zp ds flush ra sp RNG K L HA HF HKW G E N C gzh HGX HGA HGS).
Local Abbreviation l3_blkS := (DGzA_M.l3_blk ROM mem S p zp ds flush ra sp RNG K HA HF HKW G).
Local Abbreviation l4_retS := (DGzA_N.l4_ret ROM mem S p zp ds flush ra sp RNG K HA HF HKW G).
Local Abbreviation l4_goS := (DGzA_N.l4_go ROM mem S p zp ds flush ra sp RNG K HA HF HKW G).
Local Abbreviation ifpLS :=
  (DGzA_P.ifp_extLA ROM mem S p zp ds flush ra sp RNG K HA HF TFBITS AMEMCPY AHEAPa L st LB CI HFRAME HATOP HLIVE HKW).
Local Abbreviation frame_DI2S := (frame_DI2D ROM mem S p zp ds flush ra sp K HA).
Local Abbreviation frame144_DI2S := (frame144_DI2D ROM mem S p zp ds flush ra sp K HA).

(* a register back through the runs' kept-register facts, to the fact that set it *)
Local Ltac chase :=
  repeat match goal with
         | H : forall r : reg, reg_in r _ = false -> getr ?A r = getr ?B r |- getr ?A ?c = _ =>
             rewrite (H c eq_refl)
         end.
Local Ltac kreg := chase; assumption.
(* a kept-register fact over a list from a run's narrower one *)
Local Ltac frx Hfr := rewrite (Hfr _ ltac:(eapply reg_in_sub; [| eassumption]; reflexivity)).
(* the model's setters under the fields the loop reads *)
Local Ltac dss :=
  rewrite ?DeflateSetters.pending_set_gzindex, ?DeflateSetters.pending_set_strm, ?DeflateSetters.pending_set_pending,
    ?DeflateSetters.pending_buf_size_set_gzindex, ?DeflateSetters.pending_buf_size_set_strm,
    ?DeflateSetters.pending_buf_size_set_pending, ?DeflateSetters.gzhead_set_gzindex, ?DeflateSetters.gzhead_set_strm,
    ?DeflateSetters.gzhead_set_pending, ?DeflateSetters.gzindex_set_gzindex, ?DeflateSetters.gzindex_set_strm,
    ?DeflateSetters.gzindex_set_pending, ?DeflateSetters.strm_set_gzindex, ?DeflateSetters.strm_set_pending.

(** * A cell of deflate()'s own frame [SP, sp) from one DI memory to another with the same base memory (DGzA_S's
    frame_cellDD) *)
Lemma frame_cellDT : forall m1 m m' X X' a (w : nat) v,
  DI m1 m X -> DI m1 m' X' -> SP <= a -> a + Z.of_nat w <= sp -> cell s6a_segs m a w v -> cell s6a_segs m' a w v.
Proof.
  ltac2:(KReplay.run1z (kr_t_DGzA_T ()) [] "#&^Wp%1p%2p%3p%4p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1!s4%6O1S17O1S18g002;Q10Q11Q!sG%S19O1S1:pB1!t7$;Q!s%$g014DS1<Q1<g002]S1=g015dQ!s-$6CS1>p,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg00:YS1?f7f6f4O<g008cS1@g017TS1Ag00obS1Bg005iS1C!uO56GS1D!s4$!s++!s//!s5+!s8%!uy&EO1S1F!uy%!s$'S1G!s,%H!s>1O1S1IQ!tI4!t%'!sT6J!sT:!s/+G!sZ3!s^%Kg018U!vL>O6S1L!vr1g00>OS1Mg00E<S1N!sW$O1!tP$4O1O2S1Of7f5O;Q!vt$9fS1P!wcJQ1?f8f7g01;7S1Qf5O1g01<QS1R!s2&=iS1S!s2%0JBS1Tf5O1O?!t9$0loS1U!y%$0>lS1Vf5O1Q1V!tp&O3Q1@Q!sG'BRS1W!sG%W!sG-UQ1=Q1N!s?%!uR'O3O2O2O2Q!y|LQ1?f9!u|$<g0050S1Xg005LS1Y!sJ$!wv4!yg/!yI&ZO1S1[!ww1\O2S1]f5O2Q!sx$7FS1^f6g007cS1_!v'$2!t0$O2g01?AS1`Q1Bf;!{U$5O5Q!s6'8f7f6O5!|v%!s+5f0Q1AQ1BQ1IQ1JQ1KQ!xv3Q1Of9f7!xU$Q!xPP;f:Q1Qf8O1Q1R!s,%S!s,%Tf8!x<&!wP'V!s?%!x26Q1W!sB%!x,78!x,9!twR<f;Q1Qf9!tw%!s,$S!s,%Tf9!tw49!tw>9!tw;9!tw5!y|Q=f;f9O<Q1XQ1]f9!y/$Q1^f:Q1_!ts$!x}'!xh&!wE$f9!xx+!u\$f:!xxA!vSO>f=Q1Qf;!vS%!s,$S!s,%Tf;!vS4<!vS><!vS;<!vSc@f>f<O<!t<$!{LE?f=!{LVAf?Q1Qf=!u~%!s,$S!s,%Tf=!u~4=!u~>=!u~;=O!{L8!xx$=!xx+>Q1_!t@$!xx2Cf!ws$!xx+Cf@f?f>!xx7!~lIAf?!vFVDfBQ1Qf@!vF%!s,$S!s,%Tf@!vF4@!vF>@!vF;@O!~lgEfCQ1QfA!tw%!s,$S!s,%TfA!tw4A!tw>A!tw;A!tw5!x=&A!x=+BQ1_!t>$!x=2GfCfBfA!x=+GfDfCfB!x=;!upOGfEQ1QfC!up%!s,$S!s,%TfC!up4D!up>D!up;D!up<D!up+EQ1_fD!up5JfFfEfDO5f=!uNQLfKQ1QfI!uN%!s,$S!s,%TfI!#?='1@CS1aQ1BfLg00=GS1bp,1pO!#A%$3O1g00\_S1cg00]>S1d!s8$N<S1e!uS$QfJO1O2g01AFS1f!s:/O7!v<$!t'+@FS1g!t'-!#>K+hQ1c!s%$d!s6%iQ!t+&R!sp%Q!t#&R!t#9ALS1j!t#'hQ!se,S!se1S!se-g01BXS1k!sj'F[S1l!sj%!vn&1SQ1T!sX$6!sV%CcS1m!sV$!sH$!sD'4!sD%DlS1n!sA23!sA%FHS1o!x$NMfL!sh'<g01G]S!sQ$ds!vy&!v#&!uG&!sQ'5!~X%!~^'!yS$LfIfHfGO5f0!vN&NQ!xO3!w?'!vS'QfL!vS/!s5&!w:/OQ!x6,!w5/RfM!wt1M!s`6!wo:!s`0S!s`0k!s`&!we7M!we&Q!w`%O!wE+M!w`&Q1n!s<2!}j%!wVOPfO!sc'<Q!wQ-M!wQ%!s,$!u%$!sL'!wQ2!ut'P!vV<N!vV1N!vV3P!vV<!s`0S!s`0k!s`&!vV7N!vV1P!v@+N!vV-!s<1!vVUQfP!sc'!vV0N!vV%!s,$!u%$!sL'5!{#4PfMfLfK!{#-R!vc<P!vc1P!vc3S!vc<Q!vc1Q!vc3S!vc9Q!vc1S!vM+Q!vc-!s<1!vcUTf!t:+!vc0Q!vc%!s,$!u%$!sL'5!z97T!ur<R!ur1R!ur3T!ur9R!ur1T!u\+R!ur-!s<1!urUUfT!sc'!ur0R!ur%!s,$!u%$!sL'5!yU2TfQfPfO!yU-V!v#<T!v#1T!v#3W!v#9U!v#1W!ui+U!v#-!s<1!v#UXfW!sc'!v#0U!v#%!s,$S!s,%!sL%5!xq0!u6$X!u69V!u61X!tx+V!u6-!s<1!u6UYfX!sc'!u60V!u6%!s,$S!s,%!sL%5!x50XfUfTfS!x5%!uC$Z!uC9X!uC1[!u,+Y!uC-!s<1!uCU\f[!sc'!uC0Y!uC%!s,$S!s,%!sL%5!wQ-!tf$\!tP+Z!tf-!s<1!tfU]f\!sc'!tf0Z!tf%!s,$S!s,%!sL%5!w%-\fYfXfW!w%%!ts$^!t]+\!ts-_!s<+]!tsX`f_!sc'!ts0]!ts%!s,$S!s,%!sL%5!vY+nf`!tK+^!tKXaf`!sc'!tK0^!tK%!s,$S!s,%!sL%5!v>+`f]f\f[!v>%nfb!tX+`!tXXdfcQ1Tfa!tX3a!tX%!s,$S!s,%!sL%5!u{&!t3OefdQ1Tfb!t33b!t3%!s,$S!s,%!sL%!#Mt&dfaf`f_!uc%!t@OgffQ1Tfd!t@%@g01HoS1qfgO1Q1@!so%!s3&g01JFS1rg01KMS1s!t$AQ1TfeO1O8fhfg!#G~&L_S1tfgQ!#bU%p,1KO2S1u!s/$3Q18g01McS1vQ1UQ1:!u8%f0O1g00hUS1wQ!#kV$xO3O1S1yQ!sP'fif1O1Q!s?%!#Pd$i201xpB1120!~+'!vo,f!vo%!s,$S!s,%Tff!vo-hfefdfc!#Qe&f0Q1qfi!v3/j!s3$Q1rQ!v%Gh!v%$kfj!z9&tfjQ!un-Q!uB/l!uB4!u=1!tP'k!tPPi!tP$lfk!tP+k!tP<m!tP>!ve/!uz$R!s,%S!s,%Tfj!ve-lfi!xn$!ve+!u1&m!u1Pl!u1$ofn!u1+n!u1<p!u1@!tALm!tA$pfo!tA+o!tA<q!tA<!vJ/n!vJ%!s,$S!s,%Tfn!vJ-pfm!we$!z1-!tzIo!tz$rfq!tz+r!tz<t!tz>!sa$s!sa<u!sa:!u[/r!u[%!s,$S!s,%Tfr!u[-tfq!vt$!u[-tfu!tB<x!tBFu!tB%!s,$S!s,%TfuO1O5fa!#YwPyfw!sw@!#\G$aQ1Bfx!#TDEv!#Ev-!s5&!#LM-x!#M/;!s`0R!s`8!#G:9!s`0S!s`0k!s`&!#Be6v!#Be0x!#;s'v!#?0,!s<1!#<1Tzfx!sc'!#:|/v!w6%!s,$!u%$!sL'!#Xo6yfvfuft!#J?,z!wQFx!wQ1x!vo3{!wQ<y!wQ1y!s`6!wQ:!s`0S!s`0k!s`&!wQ7y!wQ1{!w;+y!wQ-!s<1!wQU}f{!sc'!wQ0y!wQ%!s,$!u%$!sL'!#Xo9|!vV<z!vV1z!vV3|!vV<!s`0S!s`0k!s`&!vV7z!vV1|!v@+z!vV-!s<1!vVU~f|!sc'!vV0z!vV%!s,$!u%$!sL'!#Xo4}fzfyfx!{#-~!vc<|!vc1|!vc2p+01@!vf<}!vf1}!vf2!sc&!vi7}!vi0!sO$!vV+}!vl,!s?5!voTp+0!tX+!si%!vu0}!vu%!s,$!u8$!sL'!#Y%6p+01A!v+<~!v+1~!v+6A!v+9~!v+4A!uk+~!v+1!s?1!v+XC!tX&!si%!v+0~!v+%!s,$!u8$!sL'!#Y;1!vs$f~f}f|!y|,!t&$!v<;!tB$!v?0!s8+!vB2D!vB8!t@$!vE4D!v+'!sE'!vH-!sB4!vKXF!ta&!sl+!vN/!s:&Q1R!s0+S!s0+!sX+!#Yn4p+01E!u]<C!u]4E!uA/C!u]1!sB4!u]XG!ta&!sl+!u]3C!u]+C!u]+C!u]+CO!#Z=1p!vY'!z'$!{9%!#ZI+!t@$!uv<E!uv4H!uZ/F!uv1!sB4!uvXJ!sq$!sl-!uv3F!uv+F!uv+F!uv+FO!#Zp4p+01I!tk/G!u/1!sB4!u/XK!sq$!sl-!u/3G!u/+G!u/+G!u/+GO!#[9/p!v%'!x~$!x/$E!#[E+!t>%!u+-I!uH1L!sB/J!uH[N!sq$!sl-!uH3J!uH+J!uH+J!uH+!#uM'!tf,M!tf/K!tf[O!sq$!sl-!tf3K!tf+K!tf+K!tf+KO!#\%,!u^+!x,$!w8$I!#\5%!t9%!u#-M!u#[!tY$P!sl&N!u#6N!u#+N!u#+N!u#+!#q3%!tHW!sp$Q!sn&O!tH6O!tH+O!tH+O!tH+O!#O4+!u>+!wD$!vQ$M!#\qSp+01U!tf$!t/&!#pG%@Q1qp+01TO!#Yk+!s6,!#RzI!tp$O1O8p+01V!se%!#S'%!s3$!#Q/:!sU$!#Y}A!vR0S!vR+S!vR+S!vR+S!vR1!tW$!sI$!sX$Q!#\T/!sG$!uj2W!ujSU!uj'Y!se%!uj-W!uj?Y!#\iHp+01X!tbSV!tb'Z!se%!tb-X!tb?Z!#\{H!vF+R!s0+S!s0+T!s0&!wL/!tU$Wp!wV'U!#];2!sJ$!u[SY!u[']p+01[!u[/[!u[?]!#]Mg!u%&!tP%^p+01\!tP/\!tP?^!#]\F!uK%!w''[!w'+[!w'+[!w'1!tS$[p!w5'Y!#]tS!u;%!uI&`!sy$!uI/_!uI?a!#^'A!sy$!sg?b!#\mD!tS$!v0+_!v0+_!v0+_!v01b!s:$p!v:']!#^I/!sG$!t`?e!t`Ib!t`+b!t`+b!t`+bO1O5f]!sZ2d!sZ+d!sZ+d!sZ+d!u<%!$;C'!#YP%!tb$!#JX$MQ1h!$;p,2S1z!wp&!sX/R!sX-!$<D7!#KY,!sM&W!sM2g01N<S1{g00ONS1|!tp&eO!v9$!s5$!sW&1S1}!t'0^Q1_g008CS1~!$S?$HgS20!sh/O2O1S21g00KZS22!sA/S23O2!sk%Q!sf$Q!sa%!t<'O2S24O1S25Q!s_%!tU+26O2S27!tZ&Xg00<MS28Q!sw%XQ25Q21!#KP&!#Cx0g!wD$p+01c!x&%5f0!wK6g!vJ%!w9<h!w9Ih!w99Q1{Q!w/+h!w/%!vx5!v30!sO'!vn%9Q!vi+!s<$S2:O2Q!v0,Q28Q!s9$!v'&9!v'1!uH7i!uHIi!uHFi!uHKi!uH,;!uH,!s<$S2<!uH5<!uH,;!xK7k!v/$p!xU'f!xK5!ua$k!uaIl!uaFl!uaKl!ua,=!ua,!s<$S2>!ua5>!ua,=!x%>!tw$m!twFm!twKm!tw,?!tw,!s<$S2@!tw5@!tw,?!wX5o!u\$!wb+j!wX5!u8$o!u8E20!u8J!sO%!u8%A!u8+!s<%S2B!u85B!u8,A!w/3!tN-1!tNK1!tN,C!tN,!$`2$2D!tN5D!tN,C!v^223!u1$!vh+n!v^+!tg-3!tgK4!tg,E!tg,!s<$S2F!tg5F!tg,E!z>4!t/75!t/,G!t/,!$l%$2H!t/5H!t/,G!un17!th$!ux+2!yN/!tH77!tH'!tE,!s9&!tB3!sE'8!sE&!tN%!sx5!sF&!s&$2!sf69!sfB9!sf,!uM,;!t$$!uW+6!uM%!t#1;!t#B<!t#,fI!#?[02<!#?[&!s0%S!s0+!s`+!#?[82=O!#;6?!sF'!#61A!sM'!}~@=!zmK=!yd,I!v=,!s<$S2J!xH5J!yd,IO!#;6/!wE'@!sg$!v%$!w0%!#>;72?!v'B@!v'I@!v'F@!v'K@!v',K!v',!s<$S2L!v'5L!v',K!v'1!uH7A!uHIA!uHFA!uHKA!uH,M!uH,!s<$S2N!uH5N!uH,M!xK7D!se$p!xU'?!#>;82C!uaID!uaFD!uaKD!ua,O!ua,!s<$S2P!ua5P!ua,O!x%>!tw$E!twFE!twKE!tw,Q!tw,!s<$S2R!tw5R!tw,Q!wX5H!sc$!wb+C!#>;82G!u8FH!u8KH!u8,S!u8,!s<$S2T!u85T!u8,S!w/3!tN-I!tNKI!tN,U!tN,!s<$S2V!tN5V!tN,U!v^3L!sa$!vh+G!#>;6K!tgKL!tg,W!tg,!s<$S2X!tg5X!tg,W!z>4!t/7M!t/,Y!t/,!s<$S2Z!t/5Z!t/,Y!un1P!s_$!ux+K!#>;BO!tH'!tE,!s9&!#>;:PO!#<R@!sF&O!#>;:Q!sfBQ!sf,!uM,!s@%!uW+O!#>;6S!t#BT!t#,g00SQ!#g?B5flushp,2ra!#gL/,2HA!#g=%Xg00TgQ1u!tE$!sL$g00<0S2[Q1hQ1C!%-7,ZO1S2\O1S2]O1S2^O1S2_O2S2`O2!t`$R;!t`ag00<kS2a!s8$1K!sz$9>!sz^H!u\&@!uR$1K!sF$!u`,Q!u[6D!%0i,2b!w7$1S2cO1S2dO2S2eO2O2S2f!s~+Q28p,1SO2S2gQ1XQ1^p,1S!%'L>2]!s}%!s$02S2hQ!t+%!t%&2aQ28!$6N'!y,%1^!$6_,zO2!sX1!ye%!$/#&!sX,g!sXCj!sX3!$$i'!#\w$!#7D'2!sg8g00CoS2i!sl'S2j!so&!s:'Q1OO2S2k!tL8l!s^,l!tO'!s:&!ve3!wX'!vQ'm!t\9GaS2n!y:$!uK-!s8+Q27!u=1!s\&M7S2o!s\,2a!s\$!s8'!#:T&}!u{-!s$1S2!yr$@Q2fQ2p!~Y,[p+02Xp+02Wp+02V!~Y$!sJ$g01OJS2qg01Og!t+$=O2S2!#fKJ!y_$8!sSK\O1O8O3g003;S2sQ2rO1Q18Q1vg01PGS2tf1g01QOS2uQ17f!#ng$1p+01`f1Q2t!t7C\!t7&`O1O8S2vQ!sn%!yL$S2w!t+$R9S2xQ2x!uc$@Q2tQ2qQ2rf2f1O3f0!~Q$6lS2yQ2tf3f!xS$zQ2t!sG$!sn${!#f%$S2|Q!sL%2f0O2Q2tf1!u%%!s{,3f2O!sj&}!s\'~Q2{!sH,4f3O3f2O2!sE%g01S>f2!sp$3S30f0n20010!s#$12!s-%0pB0120i211G!s1$1i221F!s1$2S31Q!uW+2~!#gw$!s+$1!s+$2S32f0!wyKb!vh$33!sVKa!sV%4!w@&3O2S35g01T[Q2tQ33Q35!v>%34!s1$f1O3O4i232H0pB2123O1i241H!uC$4Q1vQ2wO1eO2Q1!#jT%2bf1!y'$2cf1O1O3fsf!w9%!x^'!{r%36f2Q31Q!ueOc!u5%7Q33!sr&4O2S38g01U5!u,$7Q38!u8&3!s1$!u8%!u2'!u,,36!u,4!{2%2df2O1O3g01UO!sB&cf3!sB%e!s/'df3O1f0g01Um!sK&d!sK0f1O4O6i252E2!tL$5i262E1!s2$6i272Hx!t\$7!yD%Q1rf0!|'$p+02_O3S39eQ39g01VIQ1Bf!t%$a!sH+]p+02\p+02[f0!|;&1Xp+02^!{U%af0Q1^!s7$Q1_p!~k&!#C1$2zQ!|s0|Q2~Q2}!|>&4f!|3%!|,$!{a+Q30f1!{T=!{O%!{J%!{G-|!{G5f0!wm$3!}t$4!tB%Q3!zK$!w~%f!%'I$!s?%!y0Jd!y0%:f4!sl&!y1$g01WUf0!snN!$^D$5!sa$X2S3!#@?Y\p,2H!$5[%2fO1f6!yB$YHS3<p,2rcO!#{1$X!%Gc6!s%YD!s%:!sA>DQ!|`$!s$2S3=!s;5!s$SS3>g01ZUS3?!uf&!#<U$!s5+!uo~!uo&DQ!u?gO2S3@O2S3Ag00V:S3B!#HC2g!sM'CO1S3D!#@C&_Q3C!s>%EQ3BQ24O1S3F!sD&25O2S3GQ!st5!#q}%S3HO1S3I!st-H!s>%JQ3B!tE&!sC+!tU'2S3Kg00V_S3L!#AY+!#FC/!#F7$3MO2S3NO2S3OQ!#B3$28Q!s7%P!#@~'WPS3Q!sn,3N!~l,!#;t%3RQ3L!#CK+!sg%SQ2jQ!sm'Q3Q!sF1!sh3Tg00WmS3UQ1hQ2dO2S3V!#FY&hO2S3W!vR'd!#BR$28Q2e!sl3X!v&'!sY$Yg00XUS3Zg00Y1S3!uw$2df1O3pB0000i282HapB0128S3\Q3YQ3Z!t6'!t'/!sF$]Q!tl%!vT%^Q!ta+3M!ta+3N!ta3_!s|&!tL%3M!tL,!tF'`!sH'P!t>1a!t>&2_O2S3b!t>,2_!uy,`!t>3c!t>02_!t>5d!u^1`!u^3eQ3LQ1YQ2m!$Z;&O2S3f!xE&g!uk'fO2!xM0!sH&!t^3hQ3Lp,1S!se&iQ2g!s]/!sA+!s^3j!tT'k!tT/k!sm&!zj+k!tT3k!st8m!st'h!st/n!st&o!sf'n!st3n!st8p!uJ%G!se&q!sW%p,1G!sf1!sJ+!sg3r!t]&1^!sI$!#5[/!%Sv+2!tz/s!t;&t!t+'s!tz3s!t98u!#JN$!s%%g00YUS3vg00Z5S3wg00ZaS3xg00[MS3y!sI%\6S3z!sW$iO2S3{Q!s?$Q!s:&!%>@%2!s6'!}b$|O3S3}O3S3~g00]]S4!#Hr$^IS41Q3wO1O3S42Q2s!s3$g00^iS43!t>%_GS44Q1=f2O2S45f1Q!s@+eS46Q1=O1f3!s;%Q!sP%4O2S47f4Q!sE&O4S48O4O4g00`CS49!s<$g00`aS4:g00aES4;!s;'b0S4<g00bOS4=Q4=g00boS4>g00d3S4?Q!sQ&Q4<Q!sG$Q!sB%WS4@!tg%eBS4AQ1=Q28O2S4Bg00eeS4Cg00foS4D!sA$\O2S4E!tb$gRS4FO7Q1wQ4!t#$:!t27Q!tI9Q!tD'i7S4G!u{$!t/$13O2S4HQ4EO3g01[ZS4IQ!sG0!%CD%2S4J!s9'!#8K%2O3S4KO4Q!te1!tN>Q4HQ4CQ!s[+S4LO8O8g00jA!s\,>O2S4Mg00jcS4Nf0f2g00kUg00koS4Og00lOS4PO2S4Qg00n5!vc%f!y6$RO4S4Si294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x!#EK$<i2=4__x2!s4$=i2>4__x3!s4$>i2?4__x4!s4$?Q!{~-!|T%f3!#J$%=Q1^f1f4O2Q1^f2f!w-$TO3Q1Xf!s9$3!z?%U!|{1pB112<!s+$=!s+$>!s+$?S4Vf0!#`M'3:O1O1Q26!#`K7!sD%O2O1fnfrO6i2@7__arith!ue$@i2A6__sat3!s6$Ai2B!s6%!#LL$Bi2C!s6%5!s6$Ci2D!s6%6!s6$Di2E!s6%7!s6$Ei2F!s6%8!s6$Fi2G!s6%9!s6$Gi2H7!s6$1!#Oa$Hi2I!s7&!#L4$Ii2J!s7&!#LQ$Ji2K!s7&!tr%Ki2L!s7&!ts%Li2M!s7&!tt%Mi2N!s7&!tu%Ni2O5cstr!sy%Oi2P!s5$!tA%Pi2Q!s5$!ta%Qi2R4cstr!s4$R!s+$4Q!#H1+3AQ3DQ3EQ3FQ3GQ3IQ!#Au/3KQ3OQ3RQ3SQ3TQ3VQ3XQ3\Q3]Q3^Q3_Q3`Q3aQ3bQ3cQ3dQ3eQ3gQ3hQ3iQ3jQ3lQ3mQ3oQ3pQ3qQ3rQ3tQ!#6u0Q3vQ3wQ3x!#6H3iO1S4WO2S4X!sB'{Q3|O3O3Q40O2!s`<4W!~6%YQ3}!sR'!#6h'O3!#6g&!#63&!s+%8f2!#6/+!#6e&!s8'f4!#6Z%!{T$ZO4O4Q!#6F%!#4]9g00cOS4[!#4yS!#4:%2bO2S4\Q4CQ4J!#49&!s^AJg00iZS4]!#5>&\!#5-&5!#5%$^!sn&!#6j`Q4^!td$H!#5w3!#7^WfLS4_Q!#6A%A!t}$\O2S4`O3S4a!t8$\!t84!vuWa!vjPQ4]!uY,O7O8O8O8Q4MQ!#7_$Q4QQ1UQ4Og00mIf0f2O2Q4PO3dQ!#7P$b!|x$!#3-$:!s+$;!#7'$!#6{$!#6s$!#6k6@Q1X!#`8$Q2af1Q4TO2!#P#$4Uf!#e`&Yf2!vE$!#7,$!#S+$Yf3!s:,2af4!#U{$!#7'1!#71=f0!#M>$37O1p+038fJp,2spfIp+02bp+02cO!#5p$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$!#4b&!u]&]f6!uV%6!#nH%O2eS4cOAi2S3Hin!vr$Sf0O1Q2tQ3:f5O2Q!#WKge!#WK$!#6;~!#6;S!#De+!#4_&!#DQ'!#4p47O4f3!#5;+!#4rC!|2BB!|_$!#Ap'E!#6s$d!~uf!#4o&HQ4dO3Q4IQ!#Bm5L!}H+S!y8$!|zI!#?U09!#?U?!$98'fUfYO!#<k$!{`~!{`<4cOA!{=,!#b?,211000!s'$!sQ$!v#%!#CJ$SQ1vQ2zO1e!s5$!#dr%g01\A!#dW$]!#Xd%\O1O3e!{<2!#Yk3`!#Yk%4eO1S4f!#Mq%1_Q4e!s>%g!{k'!sa4a!sa'hO1S4i!sa-h!s>%j!|B&`!#ZN1`!sE%k!|Twp-0Q!#?l=4Y!s/'XQ3~!#?Y+!#?,'!#?'8!|z&2!|z%!sC+Z!#NK-!},F!#:}VA!u<$>O2!}L-ZO2S4l!|H&g0116S4m!sk7f6O6!}ic!#=[$!tG%EO2S4nQ4`O3!#>jk!~s'!s+%l!#>k&!#dR76!#b|,1S4oO1S4pO2S4qO3Q4J!td&n!tdt`!td7!&2v'S4rO2O3Q!tT%!#?s-!#PrHB!vj0!#?y$!#5Y%!#?UMi2T4__p!#Oz$T!{n3!#<T$3>f2!#?D&XQ1Yf4!#?A$!$$m,^f4Q4pO2f3O2!&-p%!s>%Q1\Q4rO2!sD%!si&28f4!#?r9!#?x=!s+$Tf0Q3@!$,C$!#j:'p,1Kp+031fCp+02\p,5HATOPp,3HKWO!v#%!#7R~!#7R:!#6E/4fQ!#5n'4iQ!#5?/!#5,nU!#i4&6O1S4sO2!#d>+!s4$!#d>%[Q1h!s7$S4t!wS1!#dF/4s!#dF2!#dC/!sb0!sC$!#6T9!#@&?!#]P+Z!#5i^!#4|85O6!|YB\Q4Cg00h2S4uQ!#6='1hO2S4vQ11Q2^O1O3!#MGi!#@\'JO3S4w!#LC9!si@!s[%!tz%vQ17!tj,!~aU!~S2@f!#Z[%!$9;$!~#%f1!~`$!$fN%4TQ!yI3!}j:T!$<A$!#tiSD!s%R2Q4o!#83-!s$YQ1u!&$=%!#Li%!$$o$33fNp+02]!#C{~i2U!#Zu%!#Mj$Ui2V!s7&!#\]$V!s+$!#3q;p+02FO<i2W3Hag!s:$W!s+$!$A$,^p!$5R&Zp+02YO5ei2X2_!$,s$Xi2Y3Hsp!s3$Y!$1r$n2!#D~$00012!s/&!t>%i2Z3HF!u?%Zi2[3HH!uX%[i2\3_H!#b#$\i2]4Hao!#bC$]!s{+0!s{50!s{$^3E!sS&^!sSE_3_H!sS%_!t}?!sS%`3_H!#;+$`!sSEa3_H!s3%a!sSC!vZ%!vMC!v+'b4Hao!tU%b!uWEc3E!sS&c!sSC!u}I!uvI!uooi2d3HC!wl%di2e3_H8!s3$ei2f3_H!#KP$f!wYEg4HAG!sn%g!sTEh3_H6!s3$h!sSEi3_H5!s3$i!sSC!wzEj3_H!v:%j!wzH\!xHR!sL?!xH~!xH7k3HC!z]%k!s+$!#Pj$!x:Fl4HAG!s`%l!t[Hh!sLH!x+d!s+$!w}~!w}~!w}Nm2Hc!sR$mi2n3Ha!wO%ni2o3Ha!sr%o!u4%i2p3HR!}'%p!uAQ1!sL?ai2q3HR!tG%q!t#21!uNA1!sL:i2r1v!s1$ri2s1w!s1$si2t1!$-5$ti2u2X'!s2$ui2v1X!s1$vi2w2m!s=%wi2x1m!s1$xi2y2m!to%yo").
Qed.

(** * EXTRA's spill cells across a callee's run (DI against the same base memory on both sides). zlib 1.4: the loop
    carries EXSP0, EXSP2, EXSPL and SPLD144 (the first trip's copy cell of EXSP1 is reused by the loop) *)
Lemma EXSP_DIDT : forall m1 m m' X X', DI m1 m X -> DI m1 m' X' ->
  EXSP0 m /\ EXSP2 m /\ EXSPL m /\ SPLD144 p sp m -> EXSP0 m' /\ EXSP2 m' /\ EXSPL m' /\ SPLD144 p sp m'.
Proof.
  intros m1 m m' X X' H1 H2 ((Q1 & Q2 & Q3 & Q4) & (Q9 & Q10) & (Q11 & Q12 & Q13 & Q14 & Q15 & Q16) & Q17).
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _). unfold HIGHMEM_LO, DEFL_FR6a in *.
  unfold DGzA_9.EXSP0, DGzA_9.EXSP2, DGzA_J.EXSPL, SPLD144 in *.
  repeat match goal with |- _ /\ _ => split end;
    (eapply frame_cellDT; [exact H1 | exact H2 | unfold DEFL_FR6a; lia | cbn; unfold DEFL_FR6a; lia | eassumption]).
Qed.

(** * flush_pending's premise from the HI facts (       's DflA6a_S.fp_preA_HI) *)
Lemma fp_preA_HIx : forall X, Defl6x_2.HI X -> 0 <= ds_pending X <= ds_lit_bufsize ds * 4 ->
  ds_lit_bufsize ds * 4 < 2 ^ 31 -> FlushPendF6a.fp_preA ds X.
Proof.
  intros X (B1 & B2 & Po & Av & Tt) Hp HPb. unfold FlushPendF6a.fp_preA. cbv zeta. rewrite (Defl6x_2.tfb_id X B1).
  destruct (FlushPendF6a.fp_len_equa X ltac:(lia) ltac:(lia)) as (_ & F1 & _).
  unfold BINV. repeat split; lia.
Qed.

(** * The model's trip (Defl6x_3.ex_trip at beg = pending): the copy fills the buffer, HCRC_UPDATE(beg), gzindex
    += the copy; the pending buffer's facts at it *)
Lemma trip_facts : forall Y l, gzh_extra gzh = Some l -> Defl6x_2.SI ds Y (ds_pending Y) -> 0 <= ds_gzindex Y ->
  ds_gzindex Y + (ds_pending_buf_size Y - ds_pending Y) <= Z.land (gzh_extra_len gzh) 65535 ->
  Defl6x_2.SI ds (Defl6x_3.ex_trip gzh Y (ds_pending Y)) (ds_pending Y)
  /\ ds_pending (Defl6x_3.ex_trip gzh Y (ds_pending Y)) = ds_pending_buf_size Y
  /\ ds_pending_buf_size (Defl6x_3.ex_trip gzh Y (ds_pending Y)) = ds_pending_buf_size Y
  /\ ds_gzhead (Defl6x_3.ex_trip gzh Y (ds_pending Y)) = ds_gzhead Y
  /\ ds_gzindex (Defl6x_3.ex_trip gzh Y (ds_pending Y)) = ds_gzindex Y + (ds_pending_buf_size Y - ds_pending Y).
Proof.
  intros Y l EX HSI Hg0 Hg1.
  pose proof HSI as (HY & Hb & Hp & Hpbs & Had & Hby & Hlen).
  pose proof (wf_lbs _ (dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH)) as Wlbs.
  pose proof HGX as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bx & _).
  rewrite EX in Bx. destruct Bx as (_ & _ & _ & Bs).
  pose proof (Defl6x_3.SI_cx ds gzh l Y (ds_pending Y) (ds_pending_buf_size Y - ds_pending Y) EX HSI Bs Hg0
                ltac:(lia) ltac:(lia) ltac:(lia)) as SIx.
  rewrite (Defl6x_3.ex_trip_eq gzh Y (ds_pending Y) (ds_pending_buf_size Y - ds_pending Y) eq_refl ltac:(lia)).
  replace (ds_pending Y + (ds_pending_buf_size Y - ds_pending Y)) with (ds_pending_buf_size Y) in SIx |- * by lia.
  assert (K2 : ds_pending_buf_size (copy_extra gzh Y (ds_pending_buf_size Y - ds_pending Y)) = ds_pending_buf_size Y
               /\ ds_gzhead (copy_extra gzh Y (ds_pending_buf_size Y - ds_pending Y)) = ds_gzhead Y)
    by (unfold copy_extra; dsred; split; reflexivity).
  destruct K2 as (K2b & K2h).
  pose proof SIx as (_ & _ & _ & _ & Hadx & Hbyx & _).
  unfold hcrc_update.
  match goal with |- context [if ?b then _ else _] => destruct b end.
  - assert (SIc : Defl6x_2.SI ds (crc_pending (set_pending (copy_extra gzh Y (ds_pending_buf_size Y - ds_pending Y))
                                                 (ds_pending_buf_size Y)) (ds_pending Y)) (ds_pending Y)).
    { unfold crc_pending. apply Defl6x_2.SI_adler; [exact SIx|].
      assert (Rv : 0 <= crc32_upd (cs_adler (ds_strm (set_pending (copy_extra gzh Y (ds_pending_buf_size Y - ds_pending Y))
                                                         (ds_pending_buf_size Y))))
                         (arr_slice (ds_pending_buf (set_pending (copy_extra gzh Y (ds_pending_buf_size Y - ds_pending Y))
                                                       (ds_pending_buf_size Y)))
                            (ds_pending Y)
                            (ds_pending (set_pending (copy_extra gzh Y (ds_pending_buf_size Y - ds_pending Y))
                                           (ds_pending_buf_size Y)) - ds_pending Y)) < 2 ^ 32).
      { apply crc32_upd_range. intros b Hb'. eapply arr_slice_In; [| exact Hb']. intros i Hi. apply Hbyx. lia. }
      lia. }
    split; [apply Defl6x_3.SI_gz; exact SIc|].
    unfold crc_pending. dss. rewrite ?K2b, ?K2h. repeat split; reflexivity.
  - split; [apply Defl6x_3.SI_gz; exact SIx|].
    dss. rewrite ?K2b, ?K2h. repeat split; reflexivity.
Qed.

(* zlib 1.4: one trip keeps s11 (left); the loop as a whole changes it (l4_go: left -= copy) *)
Definition TRIP_CLOB : list reg :=
  [1; 5; 6; 7; 9; 10; 11; 12; 13; 14; 15; 16; 17; 19; 20; 21; 22; 25; 26; 28; 29; 30; 31]%bv.
Definition EXL_CLOB : list reg :=
  [1; 5; 6; 7; 9; 10; 11; 12; 13; 14; 15; 16; 17; 19; 20; 21; 22; 25; 26; 27; 28; 29; 30; 31]%bv.

(** * One trip of the copy loop, from its head (+0x236c, pending = 0, left > pending_buf_size) to the join after its
    inline flush_pending (+0x25d0): __asan_memcpy of a whole buffer (DGzA_K's set-up, DGzA_B's call), crc32 over it
    when there is a header crc (DGzA_L, DGzA_B, DGzA_M.l3_blk) or not (DGzA_M.l2_skip0), gzindex += it, the inline
    flush_pending (DGzA_P.ifp_extLA). zlib 1.4 (                  ): head +0x2350, join +0x259c; the copy stays in
    s1 and left in s11 (kept); the call is crc32_z; nothing of the loop's is stored in the frame *)
Lemma ltrip_run : forall regs m1 m Y (regs0 : bvmap 5 word) l lft,
  DI m1 m Y -> AF m -> FRMSD sp m regs0 /\ SPLD S p flush sp m /\ SPLD176 S sp m -> SPLD144 p sp m ->
  EXSP0 m -> EXSP2 m -> EXSPL m ->
  getr regs 2 = zw SP -> getr regs 18 = zw 2147450880 -> getr regs 19 = zw (S + 56) -> getr regs 11 = zw 0 ->
  getr regs 12 = zw (ds_pending_buf_size Y) -> getr regs 22 = zw ((S + 40) / 2 ^ 3 + 2147450880) ->
  getr regs 25 = zw (S + 40) -> getr regs 8 = zw ((p_strm p + 56) / 2 ^ 3 + 2147450880) ->
  getr regs 23 = zw (p_strm p + 56) -> getr regs 24 = zw (p_strm p + 24) -> getr regs 26 = zw (p_strm p + 32) ->
  ds_gzhead Y = G -> gzh_extra gzh = Some l -> Defl6x_2.SI ds Y 0 -> ds_pending Y = 0 ->
  0 <= ds_gzindex Y -> ds_gzindex Y + lft = Z.land (gzh_extra_len gzh) 65535 -> ds_pending_buf_size Y < lft ->
  exists R M m1',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate + 0x2350)) : word) m s6a_rom)
      (mkst R ((waddr! (AddrA.f_deflate + 0x259c)) : word) M s6a_rom)
    /\ agree_out [(SP, DEFL_FR6a)] m1 m1'
    /\ DI m1' M (flush_pending (Defl6x_3.ex_trip gzh Y 0)) /\ AF M
    /\ (FRMSD sp M regs0 /\ SPLD S p flush sp M /\ SPLD176 S sp M) /\ SPLD144 p sp M
    /\ EXSP0 M /\ EXSP2 M /\ EXSPL M
    /\ getr R 9 = zw (ds_pending_buf_size Y)
    /\ (forall r : reg, reg_in r TRIP_CLOB = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m Y regs0 l lft HDI HAF HFR3 H144 HX0 HX2 HXL P2 P18 P19 P11 P12 P22 P25 P8 P23 P24 P26
    EG EX HSI Hp0 Hg0 Hgl Hlt.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (wf_lbs _ (dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH)) as Wlbs.
  pose proof HSI as (HY & Hb & Hp & Hpbs & Had & Hby & Hlen).
  pose proof (DGzA_9.land65535A (gzh_extra_len gzh)) as LXL.
  pose proof (Z.mod_pos_bound (gzh_extra_len gzh) (2 ^ 16) ltac:(lia)) as LXB.
  pose proof HGX as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bx & _).
  rewrite EX in Bx. destruct Bx as (_ & _ & _ & Bs).
  (* the copy's set-up *)
  destruct (l1_blkS regs m1 m Y regs0 HDI HAF HFR3 HX0 HXL P2 P18 P19 P11 P12 EG Hp0 ltac:(lia) ltac:(lia))
    as (R1 & Hms1 & A1 & A10 & A11 & A12 & A9 & Hfr1).
  rewrite Z.sub_0_r in A12, A9.
  (* __asan_memcpy(pending_buf, extra + gzindex, pending_buf_size) *)
  destruct (call_mcxES R1 m1 m Y l (Z.to_nat (ds_pending_buf_size Y)) ((waddr! (AddrA.f_deflate + 0x23c4)) : word)
              HDI HAF ltac:(apply ret_ok_even; reflexivity) EX Hg0 ltac:(lia) ltac:(lia) ltac:(lia) A1
              ltac:(kreg) ltac:(rewrite Hp0; exact A10) A11 ltac:(rewrite Z2Nat.id by lia; exact A12))
    as (R2 & M2 & Hms2 & HDI2 & HAF2 & Hag2 & B2 & Hfr2).
  rewrite Z2Nat.id in HDI2 by lia.
  pose proof (Defl6x_3.SI_cx ds gzh l Y 0 (ds_pending_buf_size Y) EX HSI Bs Hg0 ltac:(lia) ltac:(lia) ltac:(lia)) as SIx.
  rewrite Hp0, Z.add_0_l in SIx.
  pose proof (frame_DI2S m1 m M2 Y _ regs0 HDI HDI2 HFR3) as HFR2.
  destruct (EXSP_DIDT m1 m M2 Y _ HDI HDI2 (conj HX0 (conj HX2 (conj HXL H144)))) as (HX02 & HX22 & HXL2 & H1442).
  set (Y2 := copy_extra gzh Y (ds_pending_buf_size Y)) in *.
  assert (K2 : ds_pending_buf_size Y2 = ds_pending_buf_size Y /\ ds_gzindex Y2 = ds_gzindex Y /\ ds_gzhead Y2 = G
               /\ ds_strm Y2 = ds_strm Y /\ ds_pending Y2 = 0)
    by (subst Y2; unfold copy_extra; dsred; repeat split; assumption || reflexivity).
  destruct K2 as (K2b & K2g & K2h & K2s & K2p).
  rewrite <- K2b in SIx.
  set (Y3 := set_pending Y2 (ds_pending_buf_size Y2)) in *.
  pose proof SIx as (HY3 & _ & _ & _ & Had3 & Hby3 & _).
  assert (EP3 : ds_pending Y3 = ds_pending_buf_size Y) by (subst Y3; dss; exact K2b).
  assert (EG3 : ds_gzindex Y3 = ds_gzindex Y) by (subst Y3; dss; exact K2g).
  destruct (Z.eq_dec (gzh_hcrc gzh) 0) as [H0|H0].
  - (* no header crc: gzindex += the copy *)
    destruct (l2_skip0S R2 m1 M2 Y2 regs0 (ds_pending_buf_size Y) HDI2 HAF2 HFR2 H1442 HX02 HX22 HXL2 B2
                ltac:(kreg) ltac:(kreg) ltac:(kreg) ltac:(kreg) ltac:(kreg) ltac:(kreg)
                K2h ltac:(rewrite K2b; lia) ltac:(rewrite K2g; lia) ltac:(lia) H0)
      as (R3 & M3 & m1a & Hms3 & Hag3 & HDI3 & HAF3 & HFR33 & H1443 & HX03 & HX23 & HXL3 & Hfr3).
    assert (ET : Defl6x_3.ex_trip gzh Y 0
                 = set_gzindex (set_pending Y2 (ds_pending_buf_size Y2)) (ds_gzindex Y2 + ds_pending_buf_size Y)).
    { unfold Defl6x_3.ex_trip. cbv zeta.
      rewrite Hp0, Z.sub_0_r, (Defl6x_3.wrap32_small (ds_pending_buf_size Y)) by lia.
      unfold hcrc_update. rewrite H0, Z.eqb_refl. cbn [negb andb]. rewrite DeflateSetters.gzindex_set_pending.
      reflexivity. }
    rewrite <- ET in HDI3.
    assert (HHP3 : AHEAPa L RNG st LB M3) by (eapply DI_heapD; [exact HKM | exact HDI3]).
    assert (HFP : FlushPendF6a.fp_preA ds (Defl6x_3.ex_trip gzh Y 0)).
    { rewrite ET. apply fp_preA_HIx; [apply Defl6x_2.HI_gzindex; exact HY3 | dss; lia | lia]. }
    assert (LP : DGzA_P.LPRE S p sp R3 M3).
    { unfold DGzA_P.LPRE.
      split; [kreg|]. split; [kreg|]. split; [kreg|]. split; [kreg|].
      split; [exact (proj2 (proj2 HFR33))|].
      split; [exact HX03|]. split; [exact HX23|]. split; [exact HXL3 | exact H1443]. }
    destruct (ifpLS R3 regs0 m1a M3 (Defl6x_3.ex_trip gzh Y 0) HDI3 HAF3
                (proj1 HFR33) (proj1 (proj2 HFR33)) HHP3 ltac:(kreg) LP HFP)
      as (R6 & M6 & m1c & Hms6 & Hag6 & HDI6 & HAF6 & HFRM6 & HSPL6 & _ & Hfr6 & (O176 & OX0 & OX2 & OXL & O144)).
    exists R6, M6, m1c.
    split; [eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hms2|];
            eapply mstepsF_trans; [exact Hms3 | exact Hms6]|].
    split; [eapply agree_out_trans; [exact Hag3|];
            eapply agree_out_weaken; [exact Hag6 | intros x Hx; cbn [in_franges] in *; tauto]|].
    split; [exact HDI6|]. split; [exact HAF6|]. split; [exact (conj HFRM6 (conj HSPL6 O176))|].
    split; [exact O144|].
    split; [exact OX0|]. split; [exact OX2|]. split; [exact OXL|].
    split; [kreg|].
    intros r Hr. frx Hfr6. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
  - (* a header crc: crc32_z over the buffer, adler := it, gzindex += the copy *)
    destruct (l2_crcS R2 m1 M2 Y2 regs0 HDI2 HAF2 HFR2 H1442 HX02 HX22 HXL2 B2
                ltac:(kreg) ltac:(kreg) ltac:(kreg) ltac:(kreg)
                K2h ltac:(rewrite K2b; lia) ltac:(rewrite K2s; exact Had) H0)
      as (R3 & M3 & m1a & Hms3 & Hag3 & HDI3 & HAF3 & HFR33 & H1443 & HX03 & HX23 & HXL3 & C1 & C10 & C11 & C12 & C19
          & Hfr3).
    destruct (call_crcBDS R3 m1a M3 Y3 0 ((waddr! (AddrA.f_deflate + 0x2444)) : word) HDI3 HAF3
                ltac:(apply ret_ok_even; reflexivity) C1 ltac:(kreg)
                ltac:(subst Y3; dss; exact C10) ltac:(rewrite Z.add_0_r; exact C11)
                ltac:(rewrite EP3, Z.sub_0_r, <- K2b; exact C12)
                ltac:(rewrite EP3; lia) ltac:(rewrite EP3; lia) Had3 ltac:(intros i Hi; apply Hby3; lia))
      as (R4 & M4 & Hms4 & HDI4 & HAF4 & Hag4 & D10 & D2 & Hfr4).
    pose proof (frame_DI2S m1a M3 M4 Y3 Y3 regs0 HDI3 HDI4 HFR33) as HFR4.
    destruct (EXSP_DIDT m1a M3 M4 Y3 Y3 HDI3 HDI4 (conj HX03 (conj HX23 (conj HXL3 H1443))))
      as (HX04 & HX24 & HXL4 & H1444).
    set (v := crc32_upd (cs_adler (ds_strm Y3)) (arr_slice (ds_pending_buf Y3) 0 (ds_pending Y3 - 0))) in *.
    assert (Hv : 0 <= v < 2 ^ 64).
    { assert (Rv : 0 <= v < 2 ^ 32).
      { subst v. apply crc32_upd_range. intros b Hb'. eapply arr_slice_In; [| exact Hb']. intros i Hi. apply Hby3. lia. }
      lia. }
    destruct (l3_blkS R4 m1a M4 Y3 regs0 (ds_pending_buf_size Y) v HDI4 HAF4 HFR4 H1444 HX04 HX24 HXL4 D2
                ltac:(kreg) ltac:(kreg) D10 ltac:(kreg) Hv ltac:(rewrite EG3; lia) ltac:(lia))
      as (R5 & M5 & m1b & Hms5 & Hag5 & HDI5 & HAF5 & HFR55 & H1445 & HX05 & HX25 & HXL5 & Hfr5).
    assert (E0P : (0 <? ds_pending Y3) = true) by (apply Z.ltb_lt; lia).
    assert (ET : Defl6x_3.ex_trip gzh Y 0
                 = set_gzindex (set_strm Y3 (cset_adler (ds_strm Y3) v)) (ds_gzindex Y3 + ds_pending_buf_size Y)).
    { unfold Defl6x_3.ex_trip. cbv zeta.
      rewrite Hp0, Z.sub_0_r, (Defl6x_3.wrap32_small (ds_pending_buf_size Y)) by lia.
      change (copy_extra gzh Y (ds_pending_buf_size Y)) with Y2. change (set_pending Y2 (ds_pending_buf_size Y2)) with Y3.
      unfold hcrc_update. rewrite (proj2 (Z.eqb_neq _ _) H0), E0P. cbn [negb andb].
      unfold crc_pending. dss. reflexivity. }
    rewrite <- ET in HDI5.
    assert (HHP5 : AHEAPa L RNG st LB M5) by (eapply DI_heapD; [exact HKM | exact HDI5]).
    assert (HFP : FlushPendF6a.fp_preA ds (Defl6x_3.ex_trip gzh Y 0)).
    { rewrite ET. apply fp_preA_HIx; [apply Defl6x_2.HI_gzindex, Defl6x_2.HI_adler; exact HY3 | dss; lia | lia]. }
    assert (LP : DGzA_P.LPRE S p sp R5 M5).
    { unfold DGzA_P.LPRE.
      split; [kreg|]. split; [kreg|]. split; [kreg|]. split; [kreg|].
      split; [exact (proj2 (proj2 HFR55))|].
      split; [exact HX05|]. split; [exact HX25|]. split; [exact HXL5 | exact H1445]. }
    destruct (ifpLS R5 regs0 m1b M5 (Defl6x_3.ex_trip gzh Y 0) HDI5 HAF5
                (proj1 HFR55) (proj1 (proj2 HFR55)) HHP5 ltac:(kreg) LP HFP)
      as (R6 & M6 & m1c & Hms6 & Hag6 & HDI6 & HAF6 & HFRM6 & HSPL6 & _ & Hfr6 & (O176 & OX0 & OX2 & OXL & O144)).
    exists R6, M6, m1c.
    split; [eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hms2|];
            eapply mstepsF_trans; [exact Hms3|]; eapply mstepsF_trans; [exact Hms4|];
            eapply mstepsF_trans; [exact Hms5 | exact Hms6]|].
    split; [eapply agree_out_trans; [exact Hag3|]; eapply agree_out_trans; [exact Hag5|];
            eapply agree_out_weaken; [exact Hag6 | intros x Hx; cbn [in_franges] in *; tauto]|].
    split; [exact HDI6|]. split; [exact HAF6|]. split; [exact (conj HFRM6 (conj HSPL6 O176))|].
    split; [exact O144|].
    split; [exact OX0|]. split; [exact OX2|]. split; [exact OXL|].
    split; [kreg|].
    intros r Hr. frx Hfr6. frx Hfr5. frx Hfr4. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
Qed.

(** * Where the copy loop leaves: the final copy (+0x14dc) with s3 = left and s4 = a1 = beg = pending, or, output
    still pending after a flush, the shared last_flush := -1 (+0x1480). zlib 1.4: the final copy from the loop's
    exits at +0x14d8 (s11 = left, s4 = a1 = beg = 0), or the shared +0x147c with a2 = &s->last_flush *)
Definition exA_res_pc (r : (deflate_state * Z * Z) + deflate_state) : word :=
  match r with
  | inl _ => ((waddr! (AddrA.f_deflate + 0x14d8)) : word)
  | inr _ => ((waddr! (AddrA.f_deflate + 0x147c)) : word)
  end.
Definition exA_res_st (r : (deflate_state * Z * Z) + deflate_state) : deflate_state :=
  match r with inl (s, _, _) => s | inr x => x end.
Definition exA_res_post (n : Z) (R : bvmap 5 word) (M : word -> option byte)
    (r : (deflate_state * Z * Z) + deflate_state) : Prop :=
  match r with
  | inl (s1, beg1, lft1) =>
      getr R 27 = zw lft1 /\ getr R 20 = zw beg1 /\ getr R 11 = zw beg1 /\ ds_pending s1 = beg1
      /\ Defl6x_2.SI ds s1 beg1 /\ ds_gzhead s1 = G /\ 0 <= ds_gzindex s1 /\ ds_gzindex s1 + lft1 = n
      /\ ds_pending s1 + lft1 <= ds_lit_bufsize ds * 4 /\ 0 <= lft1
      /\ getr R 19 = zw (S + 56) /\ getr R 22 = zw ((S + 40) / 2 ^ 3 + 2147450880) /\ getr R 25 = zw (S + 40)
      /\ getr R 24 = zw (p_strm p + 24) /\ getr R 26 = zw (p_strm p + 32)
      /\ EXSP0 M /\ SPLD144 p sp M
  | inr _ => getr R 12 = zw (S + 76)
  end.

(** * The copy loop from its head (+0x236c) against Defl6x_3.extra_loopm at beg = 0 (U's Defl6x_3.ex_loop): fuel
    above left. zlib 1.4: from +0x2350 *)
Lemma loop_run : forall n regs m1 m Y (regs0 : bvmap 5 word) l lft,
  DI m1 m Y -> AF m -> FRMSD sp m regs0 /\ SPLD S p flush sp m /\ SPLD176 S sp m -> SPLD144 p sp m ->
  EXSP0 m -> EXSP2 m -> EXSPL m ->
  getr regs 2 = zw SP -> getr regs 18 = zw 2147450880 -> getr regs 19 = zw (S + 56) -> getr regs 11 = zw 0 ->
  getr regs 12 = zw (ds_pending_buf_size Y) -> getr regs 22 = zw ((S + 40) / 2 ^ 3 + 2147450880) ->
  getr regs 25 = zw (S + 40) -> getr regs 8 = zw ((p_strm p + 56) / 2 ^ 3 + 2147450880) ->
  getr regs 23 = zw (p_strm p + 56) -> getr regs 24 = zw (p_strm p + 24) -> getr regs 26 = zw (p_strm p + 32) ->
  getr regs 27 = zw lft ->
  ds_gzhead Y = G -> gzh_extra gzh = Some l -> Defl6x_2.SI ds Y 0 -> ds_pending Y = 0 ->
  0 <= ds_gzindex Y -> ds_gzindex Y + lft = Z.land (gzh_extra_len gzh) 65535 -> ds_pending_buf_size Y < lft ->
  lft < Z.of_nat n ->
  exists R M m1',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate + 0x2350)) : word) m s6a_rom)
      (mkst R (exA_res_pc (Defl6x_3.extra_loopm n gzh Y 0 lft)) M s6a_rom)
    /\ agree_out [(SP, DEFL_FR6a)] m1 m1'
    /\ DI m1' M (exA_res_st (Defl6x_3.extra_loopm n gzh Y 0 lft)) /\ AF M
    /\ (FRMSD sp M regs0 /\ SPLD S p flush sp M /\ SPLD176 S sp M)
    /\ exA_res_post (Z.land (gzh_extra_len gzh) 65535) R M (Defl6x_3.extra_loopm n gzh Y 0 lft)
    /\ (forall r : reg, reg_in r EXL_CLOB = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_DGzA_T ()) [] "#2kIp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3p'4g015dS10g01]KQ!s-%lg000SS11g006GS12g0011S13g001VS14O1O1S15O1S16g0000S17Q11Q13!s%4!sR&8O1S19O1S1:O1S1;O1S1<O1S1=O1S1>O2S1?Q1>g002;S1@Q!sv&9O1O1O1pB1!t3$AQ1Ag014DS1BQ1?g003;S1Cg002]S1DO1Q1Dg016CS1Ep,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg00:YS1Ff5f4f3O<S1Gg01^XS1H!s\>Q1Ff5O8S1Ig008cS1Jg01_lS1K!sI$f6f4O3Q!s<$a?S1L!sq,5flush!sL&O5g01bQS1M!sG%!s;%3O2O2S1Ng003[S1O!tR&spf7O3S1Pg01cfS1Q!sZ,8O3S1Rg01e7S!t7$S!sZ,9O4S1Tg01fHS1U!sB1:O4S1Vg00loS1W!wF$1gYS1Xf=g01hZS1YQ!xP$5iS1Z!x>/[g01i=S1\O3S1]O2g013@S1^g005LS1_!t-$Q!sZ&!s%+2!s+$!yN$`O1S1a!xM%!s$$2S1bO1S1cO3S1dQ!t]$Q1Xf>Q!tS$!sr'2Q!yb%eO1S1fO1Q!tQ%gO2Q1^!t?4!s%D2!s%O!ur&h!s,%iO1S1j!u8-!s$&S1kO1S1l!s@5!sN3mO1S1nO3S1o!uf,?!uf-2Q!u^%pO1S1q!ua&r!ua$g007FS1sp,1S!um1hO1S1t!t0%uO1S1vO2O1S1wO3S1x!t7,@!t71!w\$yO1S1z!t7&{!t7'<MS1|O1O3S1}!sf,A!w_13!vA/~O1S20O1S2!wg&22O2S23!sv$1iYS24f>!u}$3S25!sz,B!sz1y!st$26!sj&7!xS&sg00WPS28Q!uv4`O1S29O1S2:!yj$2;g00<0S2<Q1[!ua'!ts%2=O2S2>O2S2?Q1m!vC$2@O3S2A!t_,C!vC020!s`%B!t_&C!t_%2;O1S2DO3S2E!sa,D!sa-9!zg'2F!u:'Q!u5$g00F[S2Gp,1pO1Q1vO2S2HQ!te%I!te+JO3S2K!t&,E!x&1yO1S2L!t2+M!te&HO1S2NO3S2O!sa,F!w%0!uH'P!sa&Q!tm,!tb'2P!tR%RO3S2S!so,G!}O4!xd$T!sw%U!sw&V!sw51ZQ1!vP$W!t#%XO3S2Y!t#,H!w:1!sw&Z!sw&[!sw$fB!yR%\!s]$Dg01k=S2]fFO1p,1GO3S2^!sA$@Q1CQ1DO1O1g01lWp,3gzh!s3$mm!sB'fEO2O3S2_g01nOS2`p,2dsfHQ1|O3S2a!t3+oWS2bfIO1!s@&cg0050S2dQ1|g0212S2efJ!z8%f!s\%!uq$efKO1fHO2g022Mg022kS2g!tZ'!u`$l!s\%hO3S2ig00<kS2jQ24fLO1fIO2S2kQ2jfJg007cS2lfQO1!sv$4ES2mQ1?Q1?Q2mQ1AQ1A!s/,1Jg024_S2ng00obS2op,3RNGg025gS2pp,2fxfT!w9$=!~&1!s+/2!s2'!sD/3Q1p!wc%q!s,%rO!#5B:2s!x,&tfRg026hS2uO5Q!tN'2g028;S2vg029ZS2wfU!v;%fQQ1|fNO5S2xO1f1Q2uO5O4!#<I$JFS2yg00YUS2zg01OgS2{!w9$DO2S2|g02:kS2}!s9%Q1bQ1FO4g00^IS2~Q2!#5&$30fSf0O3Q1JQ!#>uKQ1Ff0f1g02;KS31Q2xO1O<!si$!#>vB1O8S32!sQ$JQ!#>o&1fP!tP&!#>j91O5Q!#>e-1O3O2S33O2!xQ%<jS34Q2hf2f!t\$4Q17Q16O1S35Q1Wg00koS36g02>KS37f0g02?RS38!yZ$@oS39O3S3:!}=,4f1O2S3;Q1XfV!s2%<O3!#Bi$i201rpB1120O2!s$,i213m1'pB0121O2i221M!s3$!sB$31R!s3$3O2!sl%!s+~!s+di243lft!uZ$4i251l!s1$5i265regs0!s5$6i271Y!s1$7i281m!s1$8i292m1!s2$9i2:4regs!s4$:S3=i2;1n!v#$;!}l$!}]%B!s2$!#4=$!zk$GQ1IQ1NQ1PQ1RQ1TQ1VQ1dQ1oQ1xQ1}Q25Q2AQ2EQ2KQ2OQ2SQ2YQ2\Q2^Q2_Q2aQ2cQ2fQ2iQ!#3?%Q2lg00]>S3>O1O2f5Q!#5>&NQ1|!#F,%2AOS3?fOO1!z_&2dQ1|Q1|O2S3@!s4&2bfOO1O2!z:$Q2d!s7&g00>OS3Ag00E<S3B!t'$!#54%8O1S3CO2S3D!s\%!#5r$24!t9$3D!{c&!t>&g02BWS3Eg00JBS3F!t=$1S3GO2Q2jQ3GQ!#=f+<O1S3HO2S3I!t`'1D!sp+f0O2S3JQ2jf0Q2bfP!u-01|g01AFS3KQ1Dg02D0S3LfQO1f!~w$M!t=&M!#5n,<!#5#%3NO2!{-'i2<1i!xN$<!#8x&0N<S3OQ1DQ3L!vK%!u[$!|9,Q!#7Z?Q2nQ!#7P&!#5{'VQ2tfTQ!#670Q2vQ2wQ3>!#6-%SQ1|fPO5S3P!#6-0Q2yQ30fU!#5AZQ31Q3P!#5<&!#4o5RO3Q!#4>%Q!#49+3PO4Q35Q!#3`'!#3W$Xf1O2!#3T&!#3O4!#3H&!#3C&!#3>&f0Q3?fQ!z\+!zQ/R!zQ3R!yp%!z,1R!z,6Q3EQ3F!sg$1S3Q!xd&QQ!yh3!y^-S!y^2Q!yY$Q3LfT!yT'R!sn&RQ!yB/!y=/Q!y8+R!y87!uY5!tD&S3S!u\,S!u\7S!u\=S!u\%T!tl&T!u\?T!u\<U!u\'U!sn&U!u\FS!u\4S3V!{oVZQ2tfX!{oBWQ1|fTO5S3W!{o8Y!{o`W!{o>V!{o9W!{o8\!{o\!y22U!{e3V!y/7V!y/=V!y/%X!x?&X!y/?W!y/<X!y/'Y!sn&Y!y/FV!y/4!u=,W!u=&S3Z!u@0W!u@=W!u@%[!tP&[!u@?X!u@<Y!u@'\!sn&\!u@FW!u@2S3]!{GV^Q2tf\!{GB[Q1|fXO5S3^!{G8]!{G`^!{G>Z!{G9^!{G8`!{G\!xn%Y!{,7Z!xk=Z!xk%_!w{&_!xk?[!xk<\!xk'`!sn&`!xkFZ!xk2!u%0[!u%&S3a!u+6[!u+%b!t<&b!u+?\!u+<]!u+'c!sn&c!u+F[!u+0S3d!zoVbQ2tf`!zoB_Q1|f\O5S3e!zo8a!zo`e!zo>^!zo9e!zo8d!#LZ$f!zr1S3g!zuJ!x`+]!zc=^!x]%h!wm&h!x]?_!x]<`!x]'i!sn&i!x]F^!x]0g02EO!vs$g02F^!w>C!#QH'ra!wK/p,2HHO<O2S3j!tv'ZQ14O1Q!#I}'!tq&!#J4'!#I8+:O1S3kO2S3lO2S3mO2S3ng01YHS3op,2rc!#Cv$!s|&3!s%g!#fa:3Q1kO1!s$cg01ZUS3p!u3&O2Q2dQ!s5+!u<~!u<&!#hJC!s$D!~h$qg02H3S3rQ2jf^Q2lQ!#PI$!s5%!#Oz$sg02HZS3t!zw$DQ2jQ1Df0i2=1x!{{$=!s9%!#Mw$I?Q2jf1!#NT$uO1i2>1y!sM$>!sS%S3vf^f^g00kUS3wQ1Df^O2!tI'!t%$!s|&1|O1g02I]S3xQ10!tM&1DQ2lQ2l!sP0!s1-0Q!s{$Q2lf0O!}v'=S3yQ3>!|j$!sD$1|O2O<O<fCO4Q3sg00V_S3zQ2;!#ep$3{!}A&2;!xJ%1|!s?&|!s4'?O!#X3/S3}Q3z!#e',!sT$~!sT'!s=&O2Q!sh,8!sT1!sv240Q3zg00CoS41!s{/4!t_'!s='!s{2!sT0!s{33g00WmS44Q1[Q2=O2S45!x-$|Q1[O2S46!so'=!~-%!uo&!sl17!sK&!sY%8g00XUS49g00Y1S4:!t&%f1O3pB0000i2?2Ha!wP$?S4;Q48Q49Q3|!#4t,?S4<Q3zQ1_!#gp33Q1u!zq%!#3z&O2S4=!v'&>!v''=!u}3=!uw8?Q3zp,1S!se&!#H-%p,1S!sf1!sJ+!sg3A!tu,!w0+!#@M$!tk,B!t+&C!tk'B!tk3B!t&8D!t&+!#rT4!#f102L!~27!tR/E!tR&F!tR'E!tR3E!tR8GQ!y3%3kO2S4HQ!y$+3k!y$+3lO2S4I!s_1J!xF&!xn%3k!xn,!xh'K!sH&!sv&!sk$L!xs1M!we%G!u3&N!we+G!we4G!u58O!}<$!#po%4P!sW'H!se0I!s\3Q!w?/G!w?&2:!vt5R!t#&S!vt'R!vt3R!te8Tp-0p-!#4s-zg00Z5S4Ug00ZaS4Vg00[MS4!#\M%\6S4X!s1&_S4YQ!s%%3>O1O1S4ZO1S4!}4$\Q!sY&2JBS4]!s1&kQ1DQ3CO2S4^Q!so$Q4ZO2S4_O3S4`!sZ+KTS4a!s1%L=!s-&^!ud+b!sa'!tG&2S4cO3!s;&3!v#$dO3S4eO3O3g00]]S4fO2Q2~Q4UO1O3Q1C!s0$g00^iS4g!ss$!s+,g00_eS4h!#qZ$3g00_GS4iQ1Df2O2S4jO4f3!sW'!s=$1O2f3Q!sX&O4!sF/!s+%!sr'!sV&3O2S4k!sM%!s['S4lO4g00`CS4m!s:$g00`aS4ng00aES4o!s;'b0S4pg00bOS4qQ4qg00boS4rg00d3S4sQ!sQ&Q4pQ!sG$Q!sB%WS4t!uU%foS4u!xa$`O2S4vg00iZS4wg00eBS4x!#:'&S4y!tb$gRS4zO7g00hUS4{Q4qO1Q4n!t7:cOS4|!sB7Q!tj9Q!te$Q!tE&!{<,}g00eeS4~Q!t{%2TO2S50O4Q4zO7S51g0116S52!s{7f5O6O7S53Q!t~A!tbB!tG%0O2S54g01[ZS55g02M<S56Q1DQ50!u-&!{<$57O3S58!tp&!tH`54Q4wQ4v!sr3!ud:6O6S59O8!s$%g00jA!sN,rO2S5:g00jcS5;f0f2Q3wQ36g00lOS5<O2S5=Q1W!s9%mIf0f2O2Q5<O3dg00n5!x~%f1O3S5>O4S5?i2@4__ffpB212@i2A8__varmap!s8$Ai2B5__wit!s5$Bi2C4__x1pB012Ci2D4__x!#A<$Di2E4__x3!s4$Ei2F4__p!sP%Fi2G4__p!sP%G!#4\3jf0!zf$!#Is0f3O2f4O2S5@!#KL$f3Q3Af4!wj&AO3Q2jf4!sM$8!#5g-!s+212C!s+$D!s+$E!s+$F!s+$Gf0!#QdUwQ2tfuQ2uO5S5B!#Qg<tQ1|fqO5S5C!#Qg7vf0O3S5D!#QjZ5C!#Qj=s!#Qj75C!#Qj7yf1O2S5E!#Y^TQ3m!#NS-4fqO1fnf?fAfCfTO9i2H7__arith!yX$Hi2I8__sat145!s8$Ii2J!s8'6!s8$Ji2K!s8'7!s8$Ki2L!s8'8!s8$Li2M!s8'9!s8$Mi2N!s8&50!s8$Ni2O!s8'1!s8$Oi2P!s8'2!s8$Pi2Q!s8'3!s8$Qi2R!s8'4!s8$Ri2S!s8'!u&%Si2T!s8'!u&%Ti2U!s8'!u&%Ui2V!s8'!u&%Vi2W4Hfu!tl%Wi2X1H!s1$Xi2Y4Wlbs!s4$Yi2Z3_H!w%%Zi2[4Hpbs!s4$[!#Lj$n201100001012!s/$!#A<%Xi2\3_H!}'%\!sSE]3_H!s3%]!sSE^2_H!s2$^!sR?!uE%_3Hfu!sS$_i2`3Hlt!s3$`i2a3Hgl!s3$ai2b3Hg!t-%bi2c3Hp!s3%ci2d3HSI!s3$di2e2EX!s2$ei2f2EG!s2$fi2g3P27!s3$gi2h3P26!s3$hi2i3P24!s3$ii2j3P2!#4D$ji2k2P8!s2$ki2l3P25!s3$li2m3P2!w:%mi2n3P1!s3%ni2o3P1!vq%oi2p3P19!s3$pi2q3P1!st%qi2r2P!sY%ri2s3HXL!s3$si2t3HX!s@%ti2u3HX!u\%ui2v4H14!tv%vi2w4HFR!tw%wi2x3HAF!s3$xi2y3HD!v,%!#RM$!sZ%!u2%!uk%!u~%!t[%!tn%:Q10Q3=!#~c~!#~c6Q4Y!#ua$O2Q3jQ3nf6!#~h'O!#~h&Q3?fP!#w,7!#|P0!s7%!#f?4P!#^Z<PO1O1S5F!#Jm$5F!#^Z>QO!#^Z:R!#^Z%5!#~r%5G!#^ZE!u2$Q!#}?cWQ2tfU!#d<84YfYO1!#9W%TQ1|fQO5S5H!#9W7V!#d@^5H!#9T=S!#9T8H!#9T7Y!#}C^R!y<%3SQ3V!x4&!yG1T!yG3T!yG7T!yG=!$=w$5I!xW&I!yG?U!yG<V!yG'J!sn&J!yGFT!yG4!yEV[Q2tfY!yE<]!yE+XQ1|fUO5S5K!yE8Z!yE`K!yE>W!yE9K!yE8]!#zqjV!ws,3ZQ3]!y;/X!y;7X!y;=X!y;%L!xK&L!y;?Y!y;<Z!y;'!$29%5M!y;FX!y;2!y9V_Q2tf]!y9<a!y9+\Q1|fYO5S5N!y98^!y9`N!y9>[!y99N!y98a!#xcaZ!xl-3aQ3d!xw2\!xw=\!xw%O!x/&O!xw?]!xw<^!xw'P!sn&P!xwF\!xw0!xuVcQ2tfa!xu<e!xu+`Q1|f]O5S5Q!xu8b!xu`Q!xu>_!xu9Q!xu8e!xu5S5R!xxJ!x[+^!x[=_!x[%S!wk&S!x[?`!x[<a!x['!$5K%5T!x[F_!x[1!tj5`!tj%!$5W%5U!tj?a!tj<b!tj'V!sn&V!tjF`!tj-!zEVgQ2tfe!zE<i!zE+dQ1|faO5S5!$6B8f!zE`!$6B>c!zE9!$6B8i!#:O^!xA/b!xA%!$5Y%5!$5Y?d!xA<e!xA'!$5Y%5!$5YFc!xA/!t>7e!t><f!t>'Z!t>&Z!t>Fd!t>+!yWVkQ2tfi!yW<m!yW+hQ1|feO5S5[!yW8j!yW`[!yW>g!yW9[!yW8m!#Yu$\!yZY!wp3g!wp<h!wp']!wp&]!wpFg!wp+g02M_Q!$[~+O1!#6C&hg02O5!sA-!#q5$5^!s[$OU!s@1Q4HQ4JQ4KQ4M!#l;&!#l9&!#jf&Q!#jZ%!#fUAyQ4wg00h2S5_Q!#hJ+[O2S5`Q11Q1:O!uh$a!#eV&5:Q5?pB212@!s+$A!s+$BQ4If!#Wd$Hi2z6__sat!s6%zi2{!s6%!#\2${!yH%!vy%5^O2S5b!vk$^!uk$O2g02P<S5cg02PZQ2{Q2{Q1BQ1DO2S5d!s-&eQ1BO2S5fQ36Q5fg02Q9S5gQ24fjO1Q1sQ2bfjO1fg!sy&QVS5hg02S1S5i!{E&jQ1|O3O1Q1B!sm+T>S5jg02T\S5kQ2bf0O1!$#w$1S5lg02U9S5mQ!tO$!#b^$nQ2wfp!sy&0!$R]$UXS5oQ1_fhQ!s-$Q24fkO1Q2bfk!yu$!s&%5n0!#[?%2!#[D'=g02ViS5p!t2%Q2}Q!ul$Q2}!u}%!u,%4fgO4O3!sg1Q5f!~mVqQ2tfo!#ef%q!~p0f3!~V+S5r!~Y/p!us%s!~\Zf3O1O<S5t!~^:m!~^&S5u!~a0f3O4S5v!~c6s!#9<$S5w!#@^0x!~fGi2|1!#aY$|Q5c!{j$|!w:$!vkL!vW2!yf%Q!zP%n!zP$f3fkO2O2Q5hQ!zA+n!zA&S5y!zD+Q5lQ!yl%t!yl-!y_%fl!yg,oO1f4!ybAQ!y]>!tI$4fkO4O3S5z!se1S5{!#8@1!xY\Q5{!#870!xA2Q5{O4Q!wnK}1z!s3$}Q5c!vM$<Q36!wncf3Q!wFY!~x&!wG?!vw4|!vwm|!vwB|!vwN~1b!s3$~!{g&!#6H&!{k_!vsOf4!vf?S5}!vUm}!vUB}!vUL!zI,!vP~!vP8!~X&!vK:~!vKm~!vKB~!vKY1_f!#=D&O2S60!vU~0Q1|f4!vI:61!vIl61!vIA61!vIRg02WHfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfSfRfQfPfOfNfMOP!vvN!vs'p!$yG%2sQ1\g02XfS62!s7%O2dO3Q1>efn!#J`2!$y{2!$:y1!s5-!$ya=63Q1\Q!t<%63!t<+S64!#KG5of0O3S65!wyX!#<v-m!#<v&66!#KZ;l!#?z&67!s?$!%7@,1O3S68!s<$!%7>,!s<$9!s<$S!t^-!s@$4S6:!s@$U!s@6;!s@$!$wp&2!%&/,eO1S6<!v@'6Q6<!v@$O!%+`$4fm!vd$3Q35Q1WQ36Q!$xz%YIS6=O2Q39O3S6>!#Ap/rf!}9$?O3S6@!#MX:!zpC!}s[!yJ%!xc$O3S6A!#ED&6B!}E`5y!}@5!wg%!wW%!wC%!w/:!w#$O3S6CO2S6D!vy&n!vy,6>Q!#E=0!vHM!}CVrQ2tfp!#T]5!#5F%jQ5kQ2b!{60o!{6+E!#@4'Q!#K~&Q6EO3!#5x,Q6EQ1|!#<w$!#@f$O2!#6,2S6F!#UY7q!#UY^6F!#UY=n!#UY76F!#UY7t!#\2\!wPNsQ2tfq!wP%!z_'!u}%r!u}\!w|/p!w|&!v2<o!v2-!{5A!zu+p!zu0!vR/u!~V%G!vU=!v];!vPMtQ2tfr!zz13Q!~E+!va/s!vahq!vaCp!vaL1Xf3Q6!%={&4fq!vh61Xf5!ve%HQ1Xfv!s2%I!vqS!~tVvQ2tft!#6'%J!~wLs!~w+K!~w7K!~w%x!~w'K!~w&pQ24fs!~w9L!~w8u!#=1$MQ!~z[L!x3>r!#<y'NQ!~}1L!~}8x!w^%O!#3$X!wS=!w?-5!{<3!uqZ6K!ul/!uV%!zfD5!zf/s!zf97!uz%PQ!u}?!v,3!#=[<!$BW+6Q6Af2!#Gi-!$B1V!#Xf0t!}}0!%<CC2O8S6QQ!y=12fs!#3W%!%<C92!%<C12O!yi$R!#l1%!#Cf,2!so&Q!sS0!s9$!#C`12!uy%!#C]2!s='!wS'6!ww/t!ww98!ww%SQ!$DG>!ww1!#3NUzQ2tfx!#3N%T!#3NKw!#3N'U!#3N6U!#3N$|!#3N&U!#3N%tQ24fw!#3N8V!#3N7y!#?G_V!#3K=v!#?G8V!#3H7|!wS%W!#3HZ!wD:yQ2tfw!#;f08Q6Af4!v#4x!v#Z4!w~0v!|gQ4O8S6X!vY24fu!|gA4!|g24!|g%Y!|g54!|g54!|g94!|g94!|g28!|g/v!#P`$Z!|j5:!x=%[Q1Xf{!#Dj@!s$'!x13!|;-9Q6Af5!zy61!wxV1f5Q6U!wf&I!wA25!zt$!wA>5!wA25!wA%\!wA55!wA55!wA95!wA95!wA29!wA/w!#5&8;!w>%]Q!|X?!w6&!#4zT~Q2tf|!#M@P{!#4w'^!#4w6^O3Q2wp+01A!#4z&^!#4z%xQ24f{!#4z8_!#4z7}!#4z__!#4z=z!#4z8_!#4z6!uC$!wN%`!$7kX!wA6|Q2tfz!wA1;Q6Af7!u|4|!~A+!u|O4f8!w~0z!#4wP8O8S6a!vV28fy!|\A8!|\28!|\%b!|\58!so&RQ!|O68!|O98!|O2<!|O/z!|O9>!x#%c!x6&@!#4jF!wA,}!~A+!wAO5f9Q6^!w/J9O8S6d!w/29!z_$!w/>9!w/29!w/%e!w/59!#4e4!s9'T!w'79!w'2=!w'/{!w'9?!w'%fQ!|/?O!#4RWp+01CQ2t!};$!#4XO!x]$!#4['g!#4[6g!#4['E!#4[&g!#4[%|Q24!sh$!#4^8h!#4^6p+0!$$s$!yHT!#4a&h!#4a=~!#4a8h!#4a:E!w[%i!#4aX!uF'@f7!uFV8f<!#4'/~!#4'P<O8S6j!ux2<f}!{zA<!{z2<!{z%k!{z5<!{z5<!#=a8<!#488<!|32@!|3/~!|39B!wV%l!we&D!#48D!w=T9f=Q6g!w'J=O8S6m!w'2=!y}$!w'>=!w'2=!w'%n!w'5=!w'5=!w'9=!w'9=!w'2A!w'-!}Q'!w-6C!w-%oQ!{a?!#49ZG!#49%E!#49SD!#49'p!#496p!#49'I!#49&p!#49$!#5P%!ui$D!#4<8q!#4<:F!#4<_q!#4<<p+01C!#4?8q!#4?:I!w_%r!#OyX!u7O;f?!wE3B!#40P@O8S6s!ul2@!so$!|-A@!|-2@!|-%t!|-5@!|-5@!|-9@!|-9@!|-2D!|-2C!|-9F!wM%u!w\&H!#46B!vNHAO8S6v!vN2A!y<'!vN>A!vN2A!vN%w!vN5A!vN5A!vN9A!vN9A!vN2E!vN2D!vN9G!vN%xQ!zx?!#3TXK!#3T%I!#3TSH!#3T'y!#3T6y!#3T'M!#3T&y!#3T+E!ug&H!#3T8z!#3T:J!#3T_z!#3T@G!#3T8z!#3T:M!w]%{!#3TX!{6CCO8S6|!tv2Dp+01F!{6AD!{62D!{6%}!{65D!{65D!{69D!{69D!{62H!{62G!{69J!vW%~!vf&L!~^A!uy2E!wq'!uy>E!uy2E!uy$70!uy5E!uy5E!uy9E!uy9E!uy2I!uy2H!uy9K!uy$71Q!yU=!~/YO!~/&M!~/TL!~/'72!~/672!~/+Q!~/&72!~/,I!ue&L!~/873!~/;N!~/_73!~/AK!~/873!~/;Q!w[%4!~/Y!tK,G!v0$!zaAG!za2G!za%5!za5H!za5H!za9H!za9H!za2L!za2K!za9N!v+%6!v;&P!}\?!u&3I!u&5I!u&9I!u&9I!u&2M!u&2L!u&9O!u&%7Q!x3;!|cYS!|c&Q!|cTP!|c+8!|c78!|c+!&5U%Q78!|c,M!uc&P!|c99!|c;R!|c`9!|cAO!|c99!|c;U!wY%:!|cY!yj-K!yj5L!yj9L!yj9L!yj2P!yj2O!yj9R!u7%!uF'T!s5%<!yv:!tp2M!tp9M!tp9M!tp2Q!tp2P!tp9S!ta%=Q!w+9!{ZYW!{Z&U!{ZTT!{Z+>!{Z7>!{Z+Y!{Z'>!{Z,Q!ua&T!{Z9?!{Z;!%10_7?!{ZA!%1387?!{Z;Y!wW%@!{ZY!yU-O!yU9P!yU9P!yU2T!yU2S!yU63<!u&&X!u&%A!yX8!tR6Q!tR9Q!tR2U!tR2T!{%9Wf1O2Q!vP7!z|Y[!z|&Y!z|TX!z|+B!z|7B!z|+]!z|'B!z|,U!u\&X!z|9C!z|;!%2g_7C!z|A!%2j87C!z|;]!xx%D!z|Y!y=2S!y=9T!y=2X!y=2W!y=9Z!y=$!tu%\!tu%!$085!t?7U!t?2Y!t?2X!t?9[!zV%!v&4!zTY_!zT&]!zTT\!zT+F!zT7F!zT+a!zT'F!zT,Y!uZ&\!zT9G!zT;!%4&_7G!zTA!%4,87G!zT;a!x]%H!zTY!x|2W!x|2\!x|2[!x|9^!z=-`!t^%!$D#3!s~0]!s~2\!s~9_!y|%!uR2!yzYc!yz&a!yzT`!yz+J!yz7J!yz+e!yz'J!yz,]!uX&`!yz9K!yz;!%5/_7K!yzA!%5287K!yz;e!xB%L!yzY!x<+!xc2^!xc9b!t;%M!tJ&!&-D$7N!tJ1g02Zg!vv$!sp$p+01H!$t^0!%OO$!x`$f0O!%R'$}p!#m?$b!wX&p+01FO6p+01EQ!&'%+3qQ3rQ2j!t%$!%PW$p+01fO1O1S7!%<_$!sB%1sQ2l!sB&!%h7+O2S7PQ!&#02!tP$=Q2jQ3v!u'+^!%}?$!v,%2Q7O!%~-0Q1sf0!t#,!s>%S7Q!tD,O1S7RO1Q!%~zM3y!uG,Q7R!sa'!sd'4Y!sd&7Qg02\FS7S!sS$!u`-!&#a&!tR'2O<O<O<p+01CO4Q7Pg00V:S7Tp+01gO1!%G0&l!s6&O2Q3{Q3}Q3~Q40g02\j!%'y37U!s\'!%+U+2Q4LQ5b!xw+!|Q$VQ42Q43Q45Q47Q4;Q4<Q4>Q4?Q4@Q4AQ4CQ4DQ4FQ4G!%+^/!%xM%HO2S7W!%xM,H!%-Q$1|Q3!%v>27X!%xJ0H!%xJ37Y!%xJ0!sh/!sF$ZQ4NQ4OQ4PQ4QQ4SQ4T!w|,!x&&zQ4UQ4V!%tk$Q!%uP&Q4_Q!%t0$S7[Q!%t-8Q!%t%3!%s0'4!%s0%5O2S7\O4f2!%s0+f1Q4kO4!%/Q+!%o?[1!&up%2S7]Q4wQ54!%nyeg00i7S7^!t5-4O2S7_Q54O3Q55!s<'8O2S7`!%p;f!sw&2!uD+a!t5$y!t&4!sk?!u$%7_g00fLS7b!s4$]Q7aO3O3Q4~Q!tz+!%ps$!%2q:!yr$C!s+$D!s+$Ei304__x4pB0130i314__x5!s4$!%_6$!ye/jf1f4O2Q1!y\$1sf1f5O2!$9q$WQ1Df4Q1|O3S7c!zt$sf3Q1_f4f5O2O2f6!{j1!{4-!%o233!s>$31f0p+022Q2h!#6i$25O1!#8B$!s0%e!s0&p+0!#O~%p+01[O!%hk$Hi329!%jo%42pB2132i33!s9+3!s9$3i34!s9+4!s9$4i35!s9+5!s9$5i36!s9+6!s9$6i37!s9+7!s9$7i38!s9+!tS$38i39!s9+9!s9$9i3:!s9'!%lF$3:i3;!s9+1!s9$;i3<!s9+!u4%<i3=!s9+!u4%=i3>!s9+!u4%>i3?!s9+!u4%?i3@!s9+!u4%@i3A!s9+!u4%Ai3B!s9+!u4%Bi3C4cstr!s4$CpB212W!s+$XO6Q1J!#;d&!#@u1!#;^'O3S7d!s5/!#CC&DQ2bQ7d!x='!sC44!sC?]!sC&]!sC-!s@%e!s@%1s!y2%1`O1!%,0$!s3'!tY,2O2O!%]:'g02][S7e!tg%p+01aO!{f%!uY9bf0O3S7!%H|+!uI+f!u++b!uI5!sC=]!sC&]!sC-!uI+f!uI/b!uI/bO1f0!uA1!#@-$f0Q1|p+01G!wn=a!}d&g!s-$!u=1g!tx+a!u=5!sC=]!sC&]!sC-!u=+g!u=/a!u=/a!#G5&!u>-!wA<!u+&h!u+6h!wC?h!wC?h!wC<h!wC?!u+2!#JoXi!#Jo%g!#JoSf!v&&iO1S7j!#Jr6j!#Jr'k!#Jr&j!#Jr+c!u@&f!#Jr8k!#Jr:h!#Jr_k!#Jr@e!#Jr8k!#Jr:kf1!%^xZ!yu6d!ym&!yr3!sJ/e!w=&l!yh+e!z,5!sC=]!sC&]!sC-!z,+l!z,/e!z,/e!z,5!{c0i!t?+f!t\5!sC=]!sC&]!sC-!t\+i!t\/f!t\/f!t\2!{aYm!{a&k!{aT!%JG$S7mO1S7n!{a7n!{a+o!{a'n!{a,g!u>&j!{a9o!{a;l!{a`o!{aAi!{a9o!{a;o!{a\!{>8!#6Q$!y@+h!y]4!sS/i!wG&p!sV+i!yp5p!yp+i!yp2p!yp/i!yp/i!yp3!{/0m!t=+j!t=5m!t=+j!t=2m!t=/j!t=/j!t=0!{,X21!{,&o!{,T!%K3$S7qO1S7r!{,7r!{,'23!{,'r!{,,k!u<&n!{,9s!{,:20!{,`s!{,Am!{,9s!{,:23!{,c!zX1l!{,1l!y>4!sS/!%9\$S7t!yQ+m!yQ2t!yQ/m!yQ/m!yQ1!zI0q!sv+n!sv2q!sv/n!sv/n!sv-!zGY5!zG%23!zGS22!u~&uO1S7v!zG7v!zG+7!zG'v!zG,o!u:%22!zG9w!zG;4!zG`w!zG@21!zG9w!zG;7!zGc!yr020!zG+]!s5$!xw1!sP/1!sP'!y/'21!y/-!s3%!y/'!#Kl$!sB+!$8Z&!s;$!t&7!#@[$S7x!t,/3!#JW%3!#JM'!st+g02^7S7y!x?-1O6!{#-u!so/2!|v'!xh&3Q7xQ1Bf?!&58'!u|%!wI$?f!u@$!wo$!&$e-1!#NN$!y/$d!s7&!&$Z41!%u+<1!#cF$z!#_X$7z!%m}>2!t;0!%gs-3O!%gs$7{!sn&{!%gsE!u2$Q!&58bp+02<!}s&:!}sGf5!ui%|!}_4!sB&!}c'!&HI%!s=&!}g+26!w}&9!}g9}!}g;;!}g`}!}gA8!}g9}!}g;>!}g\3?f3!zJ84!zJ34!zJ74!zJ=!'R&$7~!yZ&~!zJ?5!zJ<6!zJ&80!sn%80!zJF4!zJ6g02^Xf5f1!#nV827!#nV'2?!u0$81!#nV&27!#nV'2?O!#nV082!#nVB27!si%!#nV&27O2Q8!&n0/!#n>&!tH'3!#n>X!tk$83!#n>=Q7S!sN$!uC-!#n9,!tM$!#n9,\O4Q82Q7Tp+02@O!#n4/2@!w&$7UQ7V!#lh%1ZQ1iO1S84O2S85!#lp+84!#lp'!&wB$!sH%!#d71S87!#l{/84!#l{388!#l{/!sh0!sF$9!#nO/7WQ7XQ7YQ7Z!&VS/1!#m5@!&bX&!s%3[O1S8:O1S8;O1S8<O1S8=O1S8>O1S8?O2S8@!sj08>O2S8A!s:1=O2S8B!s:1:O2S8C!#n]6dO3O3O3S8D!s/%!#ne%zQ4Ug02_gS8E!sT'a!s+$bQ8@O3!s:3!t6&<O2S8FO3S8G!t%&!um-]!s+$^!s?$S8H!s=&8F!sl-_O3S8I!tV+!#p?-O!#pAF8Q7\O4f8!s='kf8!#pS%7O2S8JO4!#pI$!sg5!sK$8O2S8K!#pv/!sf'6O2S8L!t&/!s=$!y~$Mf8!&f7-!#qMa7_Q55Q!&c&'!#o{C!&dU8!&`r9:O6S8N!#pXJ9O1O2S8OQ4wQ!%{M'S8P!&bvd55Q8O!sw+Q!sua0!vO$6!u2-tO2S8RQ57O3S8S!#semeO2S8TQ4~Q!s}i50Q4w!t''yO2S8U!v4+V!t$`!#v{%vQ8U!#vp$!#x#'S8W!v%ayQ4~!&g}+S8X!su`8T!#wO/S8Y!su,|!tl[7_!su+Z!|}D4wQ!&+1$!&'~%iO1O3S8[!si+\O7S8]!&j8&!s$,!#xMLpB0130!s+$1i3D4__x6!s4$Di3E4__x7!s4$Ei3F4__x8!s4$!&Yy$F!#9Q>1WQ1Df0!%/A%f9Q2jf8!$&m$8^O!#y8%f6!%,=$!s2$8Q3Af9!&i>$8_O3Q2df5Q3Af:!s:$O2Q2jf:f8O!#yu,8f9O2f:O3S8`!#;a$f9O2S8!'gD%f9!#Lh$8bQ1JQ8aQ2jf9Q86!#@N$c!#z'7!s+G!#zO=!s+$!s>$3!s>%!&js$Ff0Q5bQ5^!&g?/p+02DO1Q2hp+02A!#Mg%!s8$b!s0,f@O1fKp+01Jp+01!s0$Up!#{2&gp+01!#_v$p+01jOBp!#{A%G!&1X$!#y0$Gi3H!s6%!#y,$Hi3I!s6%!#y&$Ii3J!s6%!#y#$Ji3K!s6%!#x|$Ki3L!s6%!#xy$Li3M!s6%!#xv$M!#xn5!#GB07|O2Q2dQ7|!#Fv/!#F>$EQ3F!#LB'O1!#Go%!s4%!#YP&!so'!#Ll$6!#D_$d!s{%8dQ2b!s:$!s{66!s{0!s4%!#YUYA!#N`%?!#N`G:O1!#Y>5!s?&!#N]&C!#N]+:!#N]-;!y7&>!#N]78e!#N]:@f0O3S8fQ!#N`Y8e!#N`@=!#N`78e!#N`:C!#YI\!x`18!x`%g!x`&gQ2b!s:$!x`69!x`0!s4%3g02`Sf:f6!#O00!wo,24!w_&!sD$g01N<S8hQ3L!sI,3L!sI/Q!#[8%!sg+]!sD'!sA%e!sA-e!sA%!uk%!tN3;!tN';!t'-!tI+;!tI';!tI7!sb&]!sD'!tI-!sA&e!sA%O!#W>[F!{\&D!{\H?!{\;?!{\-H!{\,?!{\/@!{\&C!{\9i!{\;E!#W;^8i!{YAB!{Y9i!{Y;Hf1O2S8j!#iHahf=!y-'=!y-7>!y-'>!y-7>!y-'>!y-4!sA&e!sA%!zO-!t%+?!t%'?!t%7?!t%'?!t%4!sA&e!sA%!z/[J!z/&H!z/HC!z/;C!z/-L!z/,C!z//D!z/&G!z/9!$%8:2I!#6e$l!z2\!$%;@2F!z29!$%;:2L!#i0^!xf+A!xf'A!xf7B!xf'B!xf4!sA&e!sA%!#58/]!wj,2]!wZ&!sa/!sA&e!wu'!yGWN!yG&L!yGHGO1O1S8m!yJ$S8n!yM2G!yM-P!yM,G!yM/H!yM&K!yM9!#~|:2M!#4V_!#~|@2J!yJ9!#~|:2P!#oTehfE!xI'E!xI4F!xI'FO!#<o$aaQ!w=&g02bCS8p!sV&!s<%3Q8nO2!wo,H!~8+Q36Q!sS+!sC%I!sC'!yJZU!yJ&S!wn$S8!&Ic8jf4!y52NO1O3S8r!y8&W!y8,N!y8/O!y8&R!#WR$sO5S8t!y>3u!y>;T!#3e$v!yA\u!yAAQ!yA&S8w!yD2u!yD;W!yD5S8!&;@Gf1!x#0J!x#+S8yg02bf!#s-$KQ1|fZ!#ht9M!#ht+U!}u%z!#ht'M!#ht+U!#ht2{!#htCM!si%!#ht'MO2Q8z!#ht7!tH&|!#htYUO1Q8|!#htDU!uC-!#ht-U!#ht/22O4S8}Q8{!#hw%VO!#hw0V!z8%~!#hz%85Q87Q88Q!#gSR!#gM18F!#fB0;O2S90!#ec3CO3S91!#fY6!s/%c!#eF$92O3S93O3S94!#fh/!$VOF!s+$8Lf6!#dG,6Q8M!s,$!sJ&j!sD/!#e<4!#ew%6!#ew$!s\+k!s\1!#diE!#cuO8O6!#`eG:O2S95!#cm096!#cmg95!sw+7!#cmk7_!#cb$9!'I^J!#b'D!#aKD!#`v-!tw?98Q4wQ!#^}'!#^od!s+$!s>%!#^K:Jf6Q2jf5!&d6%!#5^$f4f6!#;p&f6Q3Af2!#^6$99O3Q2jf7f5!#]}-5f6O2f7O3!#]z%6!#s\$3Af6!s^$Q8!$Xi:!#]RY!#]F,!#:c$ZO!#]<&W!#]<%ZO!'m_,p!$iu&ap+01kp+02=p+02>p+02?O=!#]%$!#\w$!#\m$!#\c$!#\Y$!#\O$!#\E$!#\;:f0O!';9'Q5hf!&5?%3g02d5!#=i$!#;jA!'p643RNGp,1Kp,2HAp,2HFp,3HKWp,1Gp+01R!#_Z'NQ5hfL!u^$2Op!#:+$!v6$PO1f}fyfufmfiQ5c!$mO$p+02SQ1]O2!s6$WQ1>f0Q1c!$0;%~S9:p+02E!$Bc%R!sQ$f`Q1]!'Q2$Q37Q1]Q6=O2O2S9;O2O6!t'2!+MJ$!t'-^p+02NO1!t2'p+02:!t/+2[!t/$2[!t/,2[!t/&O2O6faf1!&X@+LO!$Wa&!$$8&!#db$!t$$}S9<!sQ+!uz&Q9<!#=M9N!#=M+!+-K$9=!#=M'N!#=M+V!#=M19>!#=MCN!si%!#=M'NO2Q9=!#=M7!tH&?!#=MYVO1Q9?!#=MDV!uC-!#=M-V!#=M03O4S9@Q9>!#=M%W!#=M1WO1O2S9A!#=MO!#}}M!#=V'90Q!#<b$!#|J,Q!#|E'91Q4d!#{n-!#{`'!#|K14YQ8!$%v$!#|l&!#~L'8AQ90!#=l$!#|$S!#=r&8!#{;/8M!#{1-j!#{#0!#|078J!si2!s=&Kf5!sb0!#}20!#{|k!#=_%aO2S9B!#sW09C!#|2Y!#{oB9BQ4~!#zf,9D!#>pa8OQ55!#tj,9E!u0Z!#AE9;O6Q!#@eF!#@8a!$$P%!#@&&S9F!suc4wQ!#{_+9G!#@Zo!#x#l!#@6+3!s>%!#wg&B!'ap6!s%3WQ1Df7!$Bb&f9Q2df8f7!#@],8!&Ao%f<Q!#x',7f9O3S9H!s5&5Q!#w|$jf6f8O2Q8`Q8aQ!#w+~!#w+4!s+$G!#@j$!#mq-!+?D$9IO2Q9IQ!+@0%!#wS0hp+02X!#A3%[O!#we&[O1f<fNfb!#A4'!s0$lp!#A4'p+02@OC!#A9d!#=0%fSO6!#gE%LO1O1f>O6!#<k0!#9S2!#9A'!#O\L!#8Z18I!#8Z:8G!#9C+!s8&CQ4\O3O3S9J!#8E7!#8C2j!#7]8M!#7F-f5!s=&7\!'sS1!#7k/!#7PB!#6p[!#4f97O6Q!#6[F!#6-D!#49g7]!#49'K!su,!#9:9!$,UE~!sx,!#ME-!#43\!#M=77c!#M=%df5f4!#3],5!#3]$!s2$3Q3Af5!$+8$!'na%!%_/%!#M%$5O2!sg%!#F#%!#3B`2F!'LE$!#3#'!#[?$9LO2Q9LQ!'W[$!#Lm/2V!~o&YO1f:fLf`p+01jp+02<O;!~[L!~O1!~4I!#ZvU!#D@2CQ94O3S9M!#YrSMf4!}\-!s22!~>'4!#C'8!#Yq%!sO+k!sO/S9N!#Ym^9Q!#Xuc8U!#Xu/!}Va!$:S&7_!$:S$!#>t'!#>ON\!}8_!}26Jf4Q2jf3!#WC03!%0^+!'4P$2!%0q%!|x%!$KY$f4!#VsB!|q<!#V[-h!#<?+p+02X!#<4/!#<&&9p!#<&cOS!#m:+1!%g'=64p!%pp$!#sL-0g02eFS9OQ5hfMO1!#lO%N!~P&Q!#Nn$PO2!sb,!%KC10!&t3%2Z!&x4+2ZO2dO3S9!+}6%9P!#vq-!s]1B!s]-B!s]&RO2Q2D!sX:1z!sX,1z!sX&S!t7%!,'~$!t796!t7-6!s]&TO2Q2@!t7;q!t7-q!sX&UO2Q1w!t2;U!t2-U!sX&VO2Q!$8@'!sX41!sX-1!sX&WO2S9X!%HQ$!w^&O1S9Y!uR'2dQ9PQ9Y!{=&!sw$1!&|c+29O1S9!wU-9!wU'[!vD/!{4%Q!&|h/Q2z!s7$!&}V'`O1S9\!sq-\!sq&]!sQ&9S!s/'W!s/'U!s/'[!s/'T!s/'R!s/'V!s/'QQ2~Q35O1S9^!#ST&!s$-!&~@$!u],2f!zO$_Q7:O3S9`!}I-!#x-/O!#qk+!$'0/!|/=TQ6Ap+01P!|/2Q!|&%NO1Q8s!{n%P!{n92[O2S9aQ1^Q8s!zF62C!{=&S9b!x{3{!w`/S9c!sa37!zg&S9d!sa3r!zP&S9e!s\3!z9'S9f!sA32O2S9g!yz,N!yz%h!yz-8sQ9h!yz79!,-[%9i!u+1j!yiD!ya$O3S9k!s='{!s/&22!s8'r!y1'i!sA'7!s/'C!s/'!yU'2[Q!yM7S9l!'+j&9m!u6&9_!#ah%V!#~X@!yP/!#|kXX!#|k%V!$'75!#|F$Z!#|F+Q!#|F-R!#6u%U!#6u$nO5S9!$&M;W!$&M^9!$&MAT!$&M79!$&M;Z!$&M\!}K?V!}K&R!$$V$9p!}N4P!#:R'!%q2%2T!v[%q!}b%R!}b4!}X%9q!{P'!}C%!}%%!|l%!|W%!|B/!|8/!'~o$9r!#74-qQ9rO2Q!{h/!z7/!%nV8!s$/!uz>W!uz&S!ye11!uw&QO1Q9n!uc%S!#4G61!#jo%^Q9n!#4D31!#4D+!s>2!#4A0!s[37!#<#61!#4;+!sV3!#;K71!#45%s!v{,Q!v{%t!v{/nQ9t!#45-2Q!#4#0!w:61Xf3!#8x$uQ!%tw>O!$C~[\!~C&Z!~C<^!~C,U!~C/!#Md,O2S9vO5S9!$~@;[!~C`!$~@AX!~C9!$~@;^!%>K\!{A9Y!{A&!%}<13!{A&S!~:+T!vR&!+wo%!sZ,!{R24!{R+!s^%!%u$%2X!w2%x!{144!{f:4!{f?4!{f:4!{f:4!{f:4!{f&y!{f,!+,3$9z!{f/xQ9z!{f/5!{fH6!{f%{Q7!&||A!ta05!#33+v!un45!vK:5!vK?5!vK:5!vK:5!vK:5!vK&|!vK,!#W`%}!vK/vQ9}!vK/6!vKE6PQ!%x}>!#3$Z`!#3$%^!#:Z%~!#3'6b!#3'+Y!#3'-Z!zw&]!zw$:0O5S:1!#3':_f0O3S:!x8%!#3-U:1!#3-@\!#3-7:1!#3-:!%m2$:3!$Au[!x$$7!~&2X!#he+O2!y}48!zZ:8!zZ?8!zZ:8!zZ:8!zZ:8!zZ$!zW,!+1t$:4!zW-!u:%!%zj%2!+&y$:4!zh/9!zhF[Q7!'<Z?!td09!v1:9!v1?9!v1:9!v1:9!v1:9!}e%:5!v4,Y!v4%6!v4-:0Q:6!u{/:!u{F]Q!%|6>!}cYd!}c&b!#=e;f!}`,]!}`/!$2e&a!}`%7O5S:8!}`;c!#=e^:8!}]A`!}]98!}];f!$LQ_!wu$;!yy:<!yy?<!yy:<!yy:<!yy:<!}+2!+6%$:9!}+4!%}t%2!+,^$:9!z//=!z/FcQ!%zw2!}&<=!uo?=!uo:=!uo:=!uo:=!uo2]!uo%:!|g/7Q::!u^/>!u^FfQ!%~{<!|eYh!|e&f!|e<j!|e,a!|e/b!wz&e!|e%;O5S:<!|e;g!|e`<!|eAd!|e9<!|e;j!|ee?!y\?@!y\:@!y\:@!y\:@!y\2!+8/$:=!|M4a!wQ&!+0R$:=!ym/A!ymF!&vp&h!v7?!ti0A!uY:A!uY:A!uY723!uR,a!uR%>!|0/;Q:>!uA/B!uAFo!uA&!+7%=!|7Yl!|7&j!|7<n!|7,e!|7/f!wd&i!|7%?O5S:@!|7;k!|7`@!|7Ah!|79@!|7;n!|7eC!y?:D!y?:D!{r:D!{r2d!yF%A!{r4e!w4&!&-f$:A!yW/E!yWF!&rT&l!yW>!tg/E!u?:E!u?:E!u?2e!u?%B!{_/?Q:B!u-/F!u-Fx!u-&m!u-;!{]X30!{]&n!{];32!{],i!{]/j!wO&m!{]%CO5S:D!{];o!{]`D!{]Al!{]9D!{]:32!{]eG!y+:H!y+:H!y+2!,}i$:E!{E4i!vt&l!{E%E!y=/I!y=F!&o;%20!y=<!te/I!t}:I!t}2i!t}%F!{'/CQ:F!tl/J!tlE71!tl&1!tl9!{%Y4!{%%32!{%<6!{%,m!{%/n!w3%31!{%%GO5S:H!{%:33!{%`H!{%@30!{%9H!{%;6!{%eK!xj:L!xj2l!xj%I!zi4m!v\&0!zi%I!x{/M!x{F!&lH%24!x{:!tc/M!tc2m!tc%J!zO/GQ:J!tR/N!tRF7!tR&5!tR7!zMY8!zM&6!zM<:!zM,q!zM-32!vo&5!zM%KO5S:L!zM;7!zM`L!zMA4!zM9L!zM;:!zMeO!xP2oO1!s$$!z203!$FX%3!%[Q$!sP%!'sv$!xg-Q!xgF!#A9&8!xg8!yh&K!t0&q!t03R!t0F=!t0&9!t05!yoY!%do%3:!yo<!%d;,u!yo/!%d;%3!%Ph$:MO5S:N!yo;!%d0_:N!yoA!%d08:N!yo;!%d0\!yI+4!us&7!yI-s!x?3T!x?E!&hx&2<!x?6!&;b%4!wA&!$c%$!#K09<!#q&$28!x61VQ36Q1>Q5gf0!u1&7!u1&:O1O2O2Q2t!+4`3!,VG-!-/c-!+4i&!-/P$!s$'S:O!s5/!tw%\O3S:P!$~;0!tn,O!,#`$}fQQ24fuO1fgO6!uQ;;!uQ&7!uQ1U!uQ+!sj&Q:M!uE%!tF7!'Z^'!vs/v!vs'!wy+W!#37&f0!wx%!tt$6!'e\%fh!%r3%!sR$V!sR%6Z!%sg'!s|%w!wq+!yD'9!w9&<!|9%Qf0!y=/Y!y=8!tI&3!'bd%fiO6!sw,8!sw&;!z=&!'nJ$!sy,X!z89!tt'fx!yb@?!w7&;!w71Y!yb5:!tV&=!yb,!wC7;!xc12!v,,p+01@!xi=>!tX&!#4L1X!xi/!sp&Q:Q!tO=:!xl3fy!xg2Z!xg82!uV,p+01A!xm/Y!#9R,!uz'1!xy-fz!xt2<!sO&?!xt%R!xt1\!xt?!tV'>!tV%B!xz/;!sB,O2!s20!t&+[!t&8g02fW!tb,Q:RO2g02g>S:SQ!#NH&!s@+Q2dQ:R!u9/O2Q!sO/@!#}m&3=!s8,O2S:T!sc&T!s=/!#:LX!'ON%3!'ON$S:U!#:O6!'Nh&5h!wz%!#:R,!'No%3D!th%VO5S:W!#:R:!'Nd_:W!#:R@!'Nd8:W!#:R:!'Nd$:X!#:UX!wj'A!wj+>!s8,O2S:YO2Q7eQ36!|b,B!sR+?!s8,O2S:ZO2S:[Q3!}l<E!}l&!'aO1_!}l%f0!}\;A!#3,-~S:\f5Q5<g02g^S:]Q!$>{$:[Q5<O3!uJ,C!tv+@!s8,O2S:^O!$Nk%!sR,BO1Q:Z!|%%!ub/CO1Q:^O2S:_!t+$!|/+h9S:`!sc2f0O4!#4a<D!us&@!za&a!uv+^!#Xd%@!u]'+03Gf_p!$~y&A!zp&@!~C$3B!we$Q:^p+02!~U$mp!%]J&!&O5$p+01]p+01Y!${q/EQ1]O2S:bQ9:!s?/3F!$}7$9:p+038Q:bp!'-W$]Q!$|_%1Xf_!$}0$:!$}029l!y~&6!t:3gO2S:!s9%W!$}0%n!#6?%~S:d!tP3gO2Q:dp+037Q:c!tP&g!t:-g!$};,!t`&g!t`%!sL1!t`,fGfO!$}6-1@!#8'1`!#8'6S:e!s[/!xr%ef5!sj,p!&Tz%24!w`,O1S:ffqO6fKfS!v%22FO2S:g!v%/2J!v%,h!v%22FO2Q:hp+031Q:g!v%%2F!%$>,F!v%42F!v%$!sL2!wc<2MO2S:i!t`0N!t`,j!t`3MO2Q:jp+030Q:i!t`&M!t:-M!t`5M!t`%!sL1!t`=QO2S:k!t`0R!t`,l!t`3QO2Q:lp+02oQ:k!t`&Q!t:-Q!%+c&:m!tc-Q!tc%!sO1!tc%S:n!yK$CfW!xn']!yK2Df0!-SF$!y@'o!sP/!y@%op!#lN$]!yC-CO6!%IX$!yC+fiO6p+02kfcfd!sk'e!t=-3J!t2'p!sE&!&85&!t5$!#5#/qQ:p!%,K83A!%,K'3I!zc%rO2S:s!sE+!%,N&3IO!%,N,S:tO2S:u!%,QB3A!sl%!%,Q&3AO2S:vQ:r!%,T6!tQ'w!%,TX!tq$:w!%,TC3I!uI-!%,T,!tM$2O<S:x!%,W&fO4S:yQ:u!$gt$3J!%,W03!-WS$:z!$s<M!&+82!%+P'\O3S:{!s='`Q92O!%C%Djf1Q4l!%&Wa7]!$~'0:|!$eAB!,cVD8Z!sH,!%wRE!&pC%Q7]O3S:}!%>v'S:~!$fDT!$f>2!}P$1Q99O3Q5!&95%f2O!,xy&1sf3!$p\$!#AY'!s+/!,_f7f0!,\%2p+03LO!&oO%3!%:`%]p+02mp+031O7!$er,!$el@!$zj1e!#30,AO6!%UG$!#9M+;0fh!#6,%!#3&11!$hg&0Q:VO2S;1Q2h!#4K';2!sZ&:qQ;2!~~1!{Z3!{HC!w3-!{H/e!$p3F8M!&z4r!yd,a!$mY$!&xm5!sfE:}Q!&wd%a!zU$!sq2!$mqTS;3!vF0!we,f2O2f3O!$ma+!&wW$2O2Q1_!$mm$!$mo$!zS?30S;4f0!%&^$3I!zQ:30O5!zGk!z81!#Ax-2j!z2&!z&'5!#Ai3;5!z1h!,173!#5n,!$uw';6!&6Mb4wQ!&}a+_O3!#6%&;!yi,;!y%J!u/'jf0Q1_!,bk$O2Q2jf1Q1_!$ha%;8!#4<,!x[+f0!xI2f:O3!x<[!#F+2!#Eu$!w[a!$|+A!%WB'8I!s8'!&=h'cO3!&?1'!$|JG!${Z%2!${j38MO4S;9!#3Ri!xj%!#3X$aQ4}!xj+!${+`]Q55!&8OM!&4tV}Q4~Q8R!t1'59!#5VK!{P%!#<|%;:!ux$!%Xc&!$|En!{j%sf!-+t,!#\m%Df2Q5AO3S;;!#q%&!,vT%5!',u$Q2j!#5r$4O2f5O!'-,Q!#=W5lp+03Q!#=a-!|z$f7!#=^+!'-&&!|zSOR!#]LTfb!%~H=!#]F$K!#]F/!%vi-3C!u<&FO1O2S;<O5S;=!#]F1!&-6\;=!#]:@E!%ih&;>!#]=0;=O4Q!-J%H!vPV!'H{%2E!vP<L!vP0D!vP/!#:9&G!vP%?O5S;!$;>;A!#`p^;!$;>@3!%z,&S;A!v\2@O4Q!,UwF!#dRX!+$L%3I!v]<M!v]0E!v]/!+#j%3!+#j%S;B!#dL:!+#\_;B!vZA!+#\8;B!#dL:M!#~i\!zWNe!zW&G!vx<N!vx0F!vx/F!vx&I!vx'!'^6:2C!vx`!'^6@3H!vx9!-&o8g!vuQ!vhMf!vh&!&-+13!vh,O!vh0!&#/-3G!vh&J!vh'!$=w;D!vh`!$=w@3I!vh43f!s\$!vh1!+uh$h!vhO!~VY!+$s%3M!z\<Q!vr0I!vr/!#Eb,!vr%EO1S;F!~Y9!+$-_;EO1O<S;G!vx=!+$1&S;H!ze2E!~_;Q!~_]!zlE!$WU&J!vx15Q!v?:2!#s@'!u\/!uC/5!uC76PQ1Xf!$U~I!u'D!':@%2K!u'16!x},R!x}0J!x}/J!x}&M!x}'IO1f2!ua7G!xzZ2!xz$I!|q'!+td4!zL%3Q!+t6&!vW%6f2Q;I!vW3SQ1Xf!'9JG!|iY!+$y%3Q!|i<U!vj0M!vj/!%o_%3!+$?%S;JO1S;K!|i9!+$4_!t$%L!#4c>!+$78;J!|f;U!|f_!zX:k!zX&!#4W18!vl,T!vl0L!vl/L!vl&O!vl'MO1!+s+/!&>^W4!v]$M!zL+!+rI3p+03NO3Q!+qs&!vZ%8f4Q;M!zL3[Q!,dr>!v4;!$[1&N!v419Q;K!+pb4p+02J!+pe[!y9'!+pe4!y9'!+p7&!u]%9f5!y956]Q1Xf!$ZK?!|{Y!+&B%3U!|{<Y!y50!%;1-3!%7T%3!+%`%S;!$?8;!+%R_;NO1S;O!|x?!+%U8;!$?;;!-3e\!yd7n!yd&!%EM1;!vc,W!vc0O!vc/!&<6%3!/2j$5O1!+n|4!}v$!+o#[31!tS&X!tS0P!tS/P!tS&S!x8'!/64'!+n~4!t{%3Q!+nP&!w6%<f8Q;!/6726cQ1Xfq!zu@!u[/N!+mA[!y5'!+lt4!y5'!+lF&!t}%=f9!y556fQ6?!tw9!|lY!++2%3Y!|l<]!wZ0!%9Z-3!%5N%3!+'P%S;Q!|l;!+'B_;QO1S;R!|l?!+'E8;Q!|l;!-74\!xx+P!+jQ[!{U+\!vy0T!vy/!$:{&W!vy'S!{U+!+jP3p+03VO3Q!+iz&!uw%@f<Q;S!yV3lQ!,Ep:!uAT9f=Q!w\'!+h04!w\'!+gZ&!tc%Af=!w\56oQ!,Cb8!{9Y!++o%3]!{9<a!w>0!%5h-3!%0I%3!++5%S;T!{9;!++#_;T!#P[@!++#8;T!{6;!-91\!u4P;f?!z|,_!vd0W!vd/!$D5&Z!#9$&!y<&!+eA63ZO3Q!+dh&!ub%Df@!t2&`!t20X!t2/!#oQ%3!%7O$5!yj3u!,=v9!tV$!+cI6!w:$!+bp&!tV%EfA!w:56xQ1Xfz!w79!zpY!#ch%3a!zp<e!u~0!%2x-3!%-5%3!+,'%S;U!zp;!++u_;U!zpA!++u8;U!zp;e!zp\!+`?73^O3Q!+_f&!tN%HfD!v\&d!v\0\!v\/\!v\&_!y\9~Q1Xf}!xZ:!tT1E!u|'!+^A&!tT%IfE!u|571Q1Xf~!s~7!yXYg!yX&e!yX<i!uz0!%/k-3!%'@%3d!yX'V!yX;!-:9_;V!yXA!-:<8;V!yX;!-:?_!tH'G!uw$O3Q!+[\&!tH%LfH!vV&h!vV0`!vV/!$I?&c!yR8!+Zs'B!xU8!t9+MfI!u[5!$lb&1!&wb5!y8Y!#Sl%3!-9W$S;W!y;7m!uc0!%+o-3!%$a%3h!y;'XO1S;Y!y>9!-9x_!t$%Z!yA?!-9~8;X!yA;!-:%$;[!yDX!t/%OfK!vC&k!vC0c!vC/!'qC%3f!y$9!t]&1F!xC5g02hYS;\!xHV!#OB%3l!~Z;40!u$0h!u$/h!u$&k!xE']!~Z;m!xB`]!~ZAj!x?9]!x?:40!~ZWfQQ;\!vvM!'o?%3!'o?1S!|=,o!vv0g!vv/!$U`&!'nZ%S;^!vv;!'nL_;^!vvA!'nL4Sf!s\$!vv11XfUf1O!+HE%3!'nROfM!vt,!vk=!#]e%3!%9p1R!vk,n!vk0f!vk/!%9s%3i!vk'_O1fN!vk7!%9pZN!vk$!,J%'!+y/CNO8!w52Np+03h!tK&!+nN9N!+nN1N!&~9+!wc%RfNQ;_!wc5T!wc-!%:nGfIg02i3S;`!wW0!#8D,QQ;Yf!#eI$S;a!#7f3IO3S;b!vhTIfMQ;ZO<S;c!vfHMO8S;!#X_2Mp!#81%!vi>M!vi2M!vi%S;e!vl,QfMQ;XO4S;f!#7-0=Q!#8Y2S;gO2S;hO2S;iO2S;jO2S;kO2g02iNS;l!vb7p+02j!$`,%!%KA$S;mQ;ap+02^Q!sZ0m!sZ-1E!#_s%!%Ku%;afUfEO7O7Q;`Q;bQ;kg02jZ!wR'p+02bfIp+02ZfAO6!sL$cQ;jf=!s1$dQ;if9!s1$eQ;hf5!s1$fQ;gf1!un&!$XS,1!,-g$;nQ!$_H-!yp&2!yp%012~S;o!$Ya/l!s]%pQ!s>+;[Q;oQ3w!s2%O2Q;pp+02;f1g02kgS;qf1Q6=Q38Q5=f0O5S;rO2O6Q;nfaf1Q!sF$9l!sF/s!sF$7=!#8L$qf1Q38!sF,O2O6i3N2HrpB013N!tw$0!&Ux$!s$/i3O4Hfr!u?$3Oi3P5Hpost!s5$P!-}|'!$gU$!-~P43Q5HFR3'!sU$Q!/##C3R4HAF!t:%R!sTES4HDI!sT%S!sTET4Hag!sT%T!sTEU4Hms!sT%U!sT'1!sT<V3m1c!sS$V!t%712=!sS-W2M!t#%W!sREX2!-~,$3X!sR=i3Y1epB213Yi3Z4Hms!'Fc$Zi3[2L!wq%[f0!$YM$:!#Z3&AO1!$mn':[Q:\f5Q39Q!$l:-39!&;m$:!$vE&CO1O!$k~'dQ:!%ii%!$n;$!s^'_!s^$!sL%g02m2!sK,!$ki:!$kO/:Pp!$kO,Q5cQ5f!-I[=!#;&%@O1Q1|O4Q:^O4O3Q!-P5Vp!#}4$tp+03!$/d$S;tQ!-O{/p+03!'5B$;uQ1JQ!-OD-!$9B$!-Nx6p+03!'4@5S;vO!#BGC!s-&|f!'rO$!#:e'_!$y-1Q!#FnL;t!#FW0!v{DD!v{';?O4O3S;!%{C2!v'%!#BSW!%{71!$=#3wO4Q!vFGf`!#EgOI!xV&!$8~1b!v-HC!v-+<!v-%x!#Eg:H!#Eg_x!v:2!$Cq,bf!sF$!#II1f!z'&K!#EKNp+02B!#ENFH!vR&F!vR1a!vRH!+tK%4!#E]%B!~t&EO1O2S;y!vf%z!$`a$C!vi7!$/4Y!sv%31Q;z!#EhJ!sY$!#Ek2!s;$p+0!'u<'!#B'8!sb%!#B-/!s9%!#Et1a!tf%;z!#Ew4c!#Ew,J!x7Gp+02>Q!#Eu1!%&^,`!#6R%B!#5&%{!vx2!ug$>O3S;|!v~Sp!&aO&B!xU&A!$98$}!w-KBO8S;~!w15Bp!%&g%!w1AB!w15B!#F<%<0!s|'!vw'`!%z=':VO1O3S<1!sF2!#6Q0S<2!sF2!&C;1<3!sF'!'7s%!ux'1S<!+ZZ%<5!w1$!&~%'p!%-u'O3S<6!sf-]!sf17!0I\%<!zF$!$ow%e!sJ19O2S<:!sj,1sQ<9Q:VO2Q2hO3S<!$U/'sQ<4!s?%3DO2S<<!s{,:VO2S<=!u`3!&E:'<>!vc3!&Ep'<?!sA3!&Fn'<@!sA3QO2S<AQ2RO3S<B!sD3!%Ph&S<C!sA$Q!xB3S<D!,5t-!s<+EO2S<FO2S<GO2S<HO2S<IO2S<JO2S<KO2S<LO2S<MO2S<NO2S<OO2S<PO2S<!ta$RO2S<SO2S<TO2S<U!#LM0MQ!%1N2S<!vO$WO2S<XO2S<YO2S<ZO2!#Kl/!}5,p+02F!#LH%!}8%Q;{p+02:f1!#Km%|Q<Zp+02!#KU$}Q<Yp+022!s4$~Q<Xp+01nQ;`Q<0Q<Wp+01j!s4$UQ<V!s/$1Q<TfX!s1$2Q<Sf0!s1$3Q<RfP!s1$5Q<Qfe!s1$6Q<Pfd!s1$8Q<O!$|V/AO1Q!$|?1D!$|?'m!sK,!#>S$6Q<7fj!#M[$<:Q<N!$p//!sr$!$|#3D!$[D'!%7N$<[!$|#<B!$|#+J!{W%!0-g$!sB%!${|'JO!'&L0<]!${yCB!si%!${y'BO2Q<\!${v7!tH&^!${vYJO1Q<^!${vDJ!uC-!${v-!$M_$!'&L'gO4S<_Q<]!$gW%K!${s1K!vs%`!$sQS!&p'':{Q92!&p'19J!&o_O;9f4Q!&cwI!$dRD8UQ7]O3!&l-/!$fJB!$|LD!$g`B!&{Q-!sr+!${o$!$epT!w61dQ;8f1O2Q;;Q2j!$e5$!${w%3O!${w,!+lW%!#4&'!s+5!$eR7f0!&l9/!$JN-!}:&MO1f;p+02^p+0!#>A$2!$eNZ!~K,!#Ck$6Q<9fi!~r&;Q<M!~r41!${{/;yO2S<a!${{-<b!sZ&<[Q<b!~z1!{b3!{PD;3Q!$wX,!v&8p+031!$wXa!uv9<Q<L!#5W&!,%3$dQ<aQ3D!#C@%}!uSb1!$rb39!%-KG!$qgb;:!}D0S<c!$q_e!'GY%a!'GY$<d!%#5U4yQ;:O3S<eQ4~Q!si+!}iQ!vt-dQ1_f0f1O!$y#$<!0cw%f2Q3Af3!&we'dQ1s!#k#$f2f!#I^$5A!}o4!}c2!}]/!zT,!zc$!}S&!zQ\<4fe!z@&=Q<K!y{h!$~B2!$~,b]Q4w!'6A,<g!%49N;:!s^+h!$~OO3u!#6]&_!%+&$S<iO!$~C7!wY2p!%q%$!wWZ;`Q<>Q<JfH!s1$?Q<IfL!s1$@Q<HfT!s1$BQ<G!#gL/!%AX$S<jQ!%Aq1G!%Aq,30Q<jp!&R{$QQ!%A^%<Af;!s5$n!#gJ$`Q<CQ<FfD!s1$DQ<Ep!'1Q&f!#fq4!s$1!#il/8jQ!#i`3J!#i`/<k!sQ&:XQ<k!#iH%:XO2Q8!tu$Wf1Q!#i1%7Mf=f1Q!#hw$p!#hT9Q!#W51!#R5/!#VvFA!#aO'VO4O3S<l!#Vb$B!#]U-!#RV^31Q<l!#VY&!#R%$!#Q1$!#U?$`!sL%<lO4Q<V!#Tk-e!uX%i3\3B2!,$F$\!#wf%H!#wf/!#cb$Q:^O5g02mR!sH>!#9d2;1!%LP+AO1O!#[;&!-}g+p!%2p,!#4w&:VO2f0!sQ'S<m!sT/3CO1Q<m!#I&3:sQ!%ECL!%E6$:t!%Dr\tQ!%D1/!%/j3!,9~,!#57&!,9DW!#5a-!,80:!#5sT!#;x-!#5F>!#:h$!'3~+!#5C$!/}/$5=Q5>O4S<n!#5RG<f!xO,<iO2f2!#5P?X!#5P$UfF!#5M/!#mq$!+5L$!+5B$!+58$!+5-$!+4|$!+4r$!,0k$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$!u0$3!u0$3B!s+$!%5]H!#Yi'!%NM$dO6O6O!tW%Zi3]2GepB013]f0O1n200112|010211125!s'$!t/$|i3^3Bex!s_$^i3_3B1!u]%_!sr%!s?%!s8/i3`4Hfr!|/$3`!s+$^!#sZB!sL$_!#t$Da3B!/q#$3a!sSEb3B!/s2$3b!sSEc3B!/t-$3c!#u%Dd3B!/tA$3d!t$Ee3B!/s1$3e!sSEf3B!/sR$3f!vRHZ!t{Eg2R!uO%g!#vQ>!#ux$h3SI!xZ%h!#s%M!'uf:Q5<O1Q8rQ!'t|3<!&wm2!'tm\<!&wa1!'tT2<oO4Q!'t'Hei3i2Z!vW$3if0O1g01McQ8yO1g02nh!#]I$!tpB!'asTQp+01Ip+01MQ!'c6$p+02Nf|fxft!#A+/R!%cO,2D!$&F%Q!%c@$_!%cV+f0!#9w0!'rX2!'rF'!+\B+jO1S<pO2!+\?+!s4$!+\?-<pO2S<q!#I20!+\</<p!+\<2!+\9/!sb0!sC$!+\6Q!'?r2!+[$&!']=/M!%BaM!%BW/7!'[x$7!%OC0J!%OC/7!'@,8!sW/L!sK/f7!'s3$!s{+k!sD/S<rO!#[NDg030:!#JdU_!'\1/O6!%C&Y!'ItH!']R%fO2S<s!tA'!%E9`<sQ!+[K|9O6S<tQ!+ZfF!+Z9D!'tHr!wO]!+Tt1jO1!%Ie'!'tt0O!'[hk!+TK>WQ1Df!+w:$g01WU!#3:%!#pm&f1O2Q2df1!'[i16O3Q1Jf:!'[i$9HQ2jf9f7!sH'Q1sf7f8O2f9!'EA'8O2S<uQ1JQ<u!+UW$<q!#aWA!s+;!%HC;!'[s4!'Ev&!0vn%!'uZA!'P-$VO1O1f;fMfap!'ub-!'u]/!wV%!#E+$!'FFZK!#=X+!$$E;1R!'FF%!$}T10!/Bk<!s%$!&4h4S<v!/BW+<v!/BW'!t',!#>#$!#sA$!'Bm$!0Wp+2qO1O2O1S<wO3Q!';76!'AX+!'AO4!'AF,!':]/!'@|/9_Q!-'-6!#>:&!vKGS!'&~%O!vK9!ux$O3S<xp!'IT79gQ<wO3S<y!uX9!'=[&!'=R4!'=I-!uX/S<z!'=/&<{Q!'CE4!uS%!$7SW2!%$]%2!%$]6!+:B-P!#~+$|!%?r:!%$>_<|!$PE?2!%$;8<|!$T=92!%$;\!y/@U!y/&!%5~10Q!xy%Q!v6-!xk%<{!zT,!#CL$W!th9!tC3!'=I,1!t+&!'=%5sQ!|V'!t7,u!';}5!y0Y!$|y%2Y!y0BT!y0%!,'d;!$|Z_<!,'dA!$|W8<!,'d;!$|W]!y&9X!y&&!1<a13!w|&T!w|5y!w|6{!y5&[!tm7!sb-|!sb56P!'4Z3!x^Y!$zF%2!$zF$S<~!xa=X!xa$=0O1S=!xd:!$z,_!t$%2!xg?!$z08=0!xg;!-#1$=!'0ld2O2!wK6[!x/&_!x/5Q!$dtV2!%_>&`!}4B[!wQ%4!}4;!1&N_=4!}4A!1&Q8=4!wK;d!}4Wf9!$ElN2a!vW&_!vW1;!vW3Z!vW%5!vW;`!vW`5!vWA]!vW4;f!s\$!$@X3=!$@X+2c!$EiQ1Z!$Ei;!'<F,:!v83Y!v8%6!#bK$[!v;-!';sV!sj%31Q=6!$DkM1[!$Dk51[p!'<F%1!$@`>1[!$@`31[!$Dk2:!tf%=6!w95<!w9$!'<wDp+01VQ!$Db1!#65,9!#8R%!'L[$S=7!#5y2!sg$O3S=8!vuS!s`$!t&%!#75%<S=9!vzKZO8S=:!v}5Z!#6W&!v}AZ!v}5Z!$D_%=!/K7,:5!#G-$=<!w#06]Q!#7+2S==O2S=>O2S=?O2S=@O2S=A!$>M1!vx,p+01^!#<f%!'PX%=7p+01Rf5!$>M$=8Q=!sE$N!s4$9Q=@p+01J!s4$:Q=?p+01F!s4$;Q=>p+01B!s4$<Q==!$c,17IQ!#x?22b!#x?/=B!sQ&=3Q=!$;Y$>Q=3O2Q7Ifn!#x<+6]!$b#+<z!$b#0pB!#xKH!yv0=1!uy,!sQ%!ya`!#<`&!y2%!x:%!|<%9!sG&0O4Q==!{q/!#wh%!u5$`i3j3E!0_y$3j!#iOhp!#iIG!#A$M!#i<;39!#i<9=C!#i<k=C!#i<@=C!#i<Lp!#i6'n10212~120!#r9%3Y1112!+#K$~!s+$0i3k2Kz!sZ$ki3l2Kg!s2$l!vx+0!wF=!0gr,!$ht;m2Kb!sx$m!sR?2!sx+i3n2Fp!sX$n!sXKo3HY!$eb$o!ys?2!t_$p1t!y2$pi3q3Eg!s3%q!sd$qi3r3EG!sq%r!uREs3Eb!sS%s!sSEt3Ep!sS%t!sSEu3SI!sS%u!uH=i3v2TF!u6$v!s+%i3w4Hfr!#`3$wi3x2Q!#uX$x!tAEy4HXL!s`%y!}YCi3z4HX2!sT%z!sTE{4HX0!sT%{!sTE|5H144!sU%|!sUE}4HFR!sT%}!sTE~4HAF!sT%~!sTD404HDI!sT$40!sTE14Hag!sT%1!sTE24Hms!sT%2!sT'!#wm;433m1a!sS$3!t%7!$oA/442M!t#%4!sRE52!v[%45!sR?!#6KQ!#6H&pQ2tf!'4=666Q!0&Q4s!$1/$f0!$9=%kQ!/v7%!+uN3!~'$=S=!%uY2!/}bY31Q=!%uM1!/}<$!#7$,!%u7+!/{,<!vr$!#7:6Q5oQ60O1g030^S=EQ60!$TG5fh!$TD$!&|4$S=FO2S=G!s?%1sQ2lfp!$T>-S=HO2S=I!$2w?fhfh!$RT$fhO2S=JQ=F!$T;3!t?'K!$T8U!tb$=K!$T5@fp!u4'!$T/&!tA$2O<S=LO<O<fMO4S=MQ=IQ7Tfq!$T%,fq!ub%N!#zS/2WO2S=O!#zN+2W!#zN1!sH%PO!#lr/S=Q!#zQ/2W!,Wg3=R!#zT/!sh0!sF$S!#zWcA!#z`3!+FZ,7[!#f]&!+;iSJ!#yr5S=Tf2Q<r!+nN;7Q8L!#zA,8M!#zA/=UO!+;b\<tQ96O7S=!#uwC9!$Vu~!ud$vQ4~Q!17{K!$GZ-!$HQV^Q!$YT%_!,PH1!u;ayQ4~!+=gL!v/C!-Hk8!x9:h!$QmD!#yt1;!#V,$W!#yw~!#ywAJf7Q2jf6!+?]%S=XQ1WQ1Df5f7O3S=!28F$!+Ij%7!+p$$=ZO!,O8+8!s:&!1l|$!+JT$!sZ%!,O;$5!#y|%8aQ!,Ny$!$Lq'8f9O2S=!1lm%=\Q=P!#8p$!#4;+!s+J!#z/U!+VO1Q2efuO1Q2b!s,%!'+i$rf;f<fFfJfXfYfZf[!#ymg2O6Q5oQ!0B:%1Q=E!s2&!#;60!#89/!#8&'=OQ=QQ=RQ!#6c?!#6fK!+gC,!,es$!+hM7!,#/+B!&NB%!&Np,dQ8F!+gwL=Tf7!#6j7j!#6e+!#6PH!#61f!+U@a!,`3$!1G-L!$0O91Q8N!sdE!+cXq!sH;!,^WC!$04H!#5'=!#5,mB!+dbB=XQ!#4q'2Q!#4g&4Q=[!#y0%!&PE+9O2f<!#4s&!+dC,!,\^/!#4Q[!#4WU!s+$G!&Q=$!#4`4fr!#4b8!#4`&V!#4b'B!#4bi!0YK$!-;h&Q7y!#4q'O!'%#%!0fY&1|fgO2S=]O2S=^!%=++=^!'&@,fk!sS+hO2S=_O!'&3/!sr$=]O!'&0/!sZ$=_!1Nr%!sU&:`!sU0!#JS2=GQ!#IwF!#Im$=H!#ITYHQ!#Ht+!#7^6!$cfr!+b3-!}DE!$ho'7]!$:M+!}=$!$TmI2j!$hX$!&bc%s!&p-%O!$Tr7!0:''fVO3!z;L!z/14O6Q!0m8%PO6!0uO%o!0uO'j!yz%5g0320fo!s<2O6i463LX!{`$46i473LX!{C$47i484HlenpB0148i493Hby!s3$9!#[HC4:3Had!sS$:!#WdB!s+$!1KVD4;2Hp!sx$;!sRE<2Hb!sR$<!sRE=2HY!sR$=!sR?!#aZ$212!sR$2_!s+$`!s+$!1mH$!0bR$c!s+$!up$!#dl$2f!s+$g!s+$h!s+$i!s+$j!s+$k!s+$!1L5$m!s+$!2Gx$o!s+$!uf$2q!s+$r!s+$!0lI$!1Lr$!1M,$v!s+$w!s+$!1u?$!1IOMi4>2IHpB014!1uN$;f0!'7c%;o").
Qed.

End Walk.
End FXG.
