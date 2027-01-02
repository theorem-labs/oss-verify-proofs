(*                   (zlib 1.4): the P twin of flush's 1.4                    (                                ) on the dsl plain 1.4 image, by        's route:
   tablify value mode against a table of AddrP names with flush-1.4 values (                    every deflate function of the driver is
   placed in flush's 1.4 image by content) +                  (6 -> 6p names, s6_segs -> DPImg.psegs, DS6 ->           ). The statements and
   proofs are flush's 1.4 ones. *)
                                                  
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table                          md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod BitsLib TrSmallModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel TreesTab CompressModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import TreesRod6p Callee6p TreesApi6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*                     step 3: LAST import, text-local *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_CompressBlk6_1p () := KReplay.lz_vm "#$kIC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tV/!vV4Z00C<!tRZ4D17b3D6P?CompressBlk6_1p3FXG4Walk2CI!uz25Logic3and00C9!tGZ2E17BitsLib2BRC:!u6_2DP5DPImg5psegs!yy>Z02!t9a3D6P:TreesRod6pAtrees_rod_clear6p!wP~4PURE!w7_6MemRel9!s7$_out!yM~2GIC56Stdlib6ZArith6BinInt1Z2le!wj@1!s`>t!sB<3add!sC=pow!ud~5KREGS!|682eq00C8!#3&ZPropExec4getrK!#4^C!#5s,!tR-4True01!yR_:SymEx2Expr2zwC!#5Jw;ds_bi_valid!vj:x00I!vj[6CatSim6msteps!w[hmkst!#3Wd6Segs6p7s6p_rom!#9i;4bool00!{K=ltb!w`}sym_next!y\_9!y\%Tac6reg_in!}J~5CLOBIK!vkA2!vNl=!tV'Model3PBB!t%l9Send!s}$4BINV!#?Wx7tree_id00!u-l6ZIface3arrC!u&~fc!t+~_dl!t+y>ds_lit_bufsize!w;s7arr_len!u3}pending_buf!t3y9!#8]$!t-|:!u;,!#FEf3BRH!sn_8DSLayout8dsl_SIZE!sth=p!wp/!#<E8or!#I@`!#E/%;sub_franges!vpg6BR_out!u}h;dsl_scalars!swh:dsl_arrays!#87lTreeM!s0$tree_len!t{i9dsl!xu$A!xUf6mappedC!#O|7notK!#S9B2!uJh<!x@$!#?{e!uM&4cell!u2<3nat!#VT-!sE71!zhnym_buf!w&86eq_ind!|pg8BR_cells!v^f5!so%!#:fvget!v$85proj!w<a!#Tz&5tr_lo!#Uso3R6p!tjlhi!sqh8tr_sdesc!sth@!~h%_rod_apart!v^p9trod_ok6p!#L`;>pow_pos_nonnegI!#R[<!#ML<:pow!sf&!#JK<list01I4!sj&9micromega:ZM!s1';!t#%!um$!#ao=!sr%0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#8c<!v>%!uvG3!wI<8B!sJ&C!z:@CZ!sT$Checker_sound!#[Q72eq!#[k3!#Rs21!t:A=!t:0C!zh<4find!v^E!w%F7!|;@3!sD@!#8mhAlength_code!#;xd!s}+>tr_!t$-!#LVx=!u2/a!u-h?dist!v's<tr_!s~+!#]^z!u-+!v#iAextra_lbits!y-r!t$-!y-z!u2/!v,jbase!{8+!v,p!t$-!v,z!u2/!y4pd!y4|d!y4~!y4%d!y4n?!w$$!}9%!#3<o!s~+!#3<y!u-,a!#kC<sub!sC<8ltb_spec!#B&;8BoolSpec00!#=4+5Lists7ListDef6Forall02I!vV^6!#kH$8sideco!#}Yb!st+c_deno!#m2i3mkEC!#Sp;app!#HvA2!tUi6NoVals!#na}3cbF!vQjF0'K!y,o5!st_!#x{,4e!#GJ$!tjo1K!$37?5Instr;branch_!sX$6!uDp3!stp!#Ew_!#Yr%<cell_read_a!#Xy88!#[{$_r!#LfH!$&a<6modulo!#5^<mul!sc=of_na!$'J<9mod_small!tuI5!#}Zd3rdnC!x>i2ed!#d&C1!$;3:?!s<26BvBase=bytes_le_to_Z!#8iB1!#7se9scs!#7tn=!tj%_of_rev!#QK73and!u2a!t=,7pins_ok!#W\<prod00I!}zo0K!t<A1C!x#:3nthK!#St?!#\D/2!{}D5Psatz06!sOK2!tLN!#WpF6!u`,7Classes?Relation!s6&;reflexivity!sTEBPreOrder_R!s]&e!#3E;;le_preorder!xn<:comparison!w~>!sL/2!#WHD4!#3Ijvv!{mi8vb_goals!u~<3nat!$'sm;LmatchModel8wb_range!t+yp!t+s!#Jk$Tab!#[,/bound!t2u!#Y2,!t0z!#W;/!t2{!#S4-!u>~!#Q9'!wT{!#OB+!t0%!}~i3vf!#:ni8f!~#&!#;eirg!su$!#PRe6region00K!srm!#@Of7flat_ok!#PQ<s!xVa!u&'sok!t5@fs!#Ayi8!w{&!xrj;symex!#m;$!#R<~cbC!y1f9sym!$Wl%1!ztgsentry!#D/`!ti5!#Y=f3run!xPj!uZ$!ti%!z^<6!#7d$!$[`=N00C!$PA?;bv_unsigned!sPA5bv_eq!~<gregs_ok!}wh_reg!#6Wjchanged!stjsr_pi!$7d`!u\&5sr_i!#5Fginv!w?i4s_pc!snf9mem!#Qad!vF+_log!{+A4BvWf!#|F9x!#OL-!#Yp1tra!x:h6s!$4{$!yzh:!$SI$_sub".
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*                     step 3 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                     step 1 *)
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
End FXG.
Local Opaque length_code_a dist_code_a extra_lbits_a base_length_a extra_dbits_a base_dist_a
             static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl bl_order_a extra_blbits_a.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma pb_read4m : forall segs mem P n (t : arr) i a,
  cells segs mem P 4 2 n (arr_get t) -> 0 <= i < n -> a = P + 4 * i ->
  exists bs, rdn segs mem (zw a) 2 = Some bs /\ bytes_le_to_Z bs = pb t i.
Proof using .
  intros segs mem P n t i a Hc Hi ->. unfold pb.
  apply (cell_read_at segs mem (P + 4 * i) 2 (arr_get t i)); [exact (Hc i Hi) | reflexivity].
Qed.
Lemma wb_read1m : forall segs mem P n (d : arr) i a,
  cells segs mem P 1 1 n (arr_get d) -> 0 <= i < n -> a = P + i ->
  exists bs, rdn segs mem (zw a) 1 = Some bs /\ bytes_le_to_Z bs = wb d i.
Proof using .
  intros segs mem P n d i a Hc Hi ->. unfold wb.
  pose proof (Hc i Hi) as H. replace (P + 1 * i) with (P + i) in H by lia.
  apply (cell_read_at segs mem (P + i) 1 (arr_get d i)); [exact H | reflexivity].
Qed.

(* [comment removed for export] *)
Lemma srl_eq : forall v value bv, 0 <= v < 2 ^ 16 -> v = wrap16 value -> 1 <= bv <= 16 ->
  (zaluw ALU_SRL v (szwrap 32 (16 - bv))) mod 2 ^ 16 = Z.shiftr (wrap16 value) (Buf_size - bv).
Proof using .
  intros v value bv Hv -> Hbv. unfold zaluw. rewrite zw_srlw, u_zw. unfold Buf_size.
  rewrite (szwrap_small 32 (16 - bv)) by (change (2 ^ (32 - 1)) with 2147483648; lia).
  rewrite (Z.mod_small (16 - bv) 32) by lia.
  rewrite (Z.mod_small (wrap16 value) (2 ^ 32)) by (change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536 in Hv; lia).
  pose proof (Z.pow_pos_nonneg 2 (16 - bv) ltac:(lia) ltac:(lia)) as Hp.
  assert (Hq : 0 <= wrap16 value / 2 ^ (16 - bv) < 2 ^ 16).
  { split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|]. nia. }
  rewrite (szwrap_small 32) by (change (2 ^ (32 - 1)) with 2147483648; change (2 ^ 16) with 65536 in Hq; lia).
  rewrite Z.shiftr_div_pow2 by lia.
  rewrite (Z.mod_small _ (2 ^ 64)) by (change (2 ^ 64) with 18446744073709551616; change (2 ^ 16) with 65536 in Hq; lia).
  apply Z.mod_small. exact Hq.
Qed.

(* [comment removed for export] *)
Lemma byte1_eq2 : forall e nb, e mod 2 ^ 16 = nb -> wrap8 ((e / 2 ^ 8) mod 2 ^ 8) = wrap8 (Z.shiftr (wrap16 nb) 8).
Proof using .
  intros e nb E. rewrite <- (byte1_eq e nb E). f_equal.
  rewrite <- (Z.mod_small ((e mod 2 ^ 16) / 2 ^ 8) (2 ^ 8)).
  2:{ pose proof (Z.mod_pos_bound e (2 ^ 16) ltac:(lia)) as B.
      split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|]. change (2 ^ 8 * 2 ^ 8) with (2 ^ 16). lia. }
  rewrite <- !Z.shiftr_div_pow2 by lia. rewrite <- !Z.land_ones by lia.
  rewrite !Z.shiftr_land, <- !Z.land_assoc. f_equal.
Qed.

(* [comment removed for export] *)
Lemma srl_eq' : forall v value bv, 0 <= v < 2 ^ 16 -> v = wrap16 value -> 1 <= bv <= 16 ->
  (zaluw ALU_SRL v (szwrap 32 (0 - bv + 16))) mod 2 ^ 16 = Z.shiftr (wrap16 value) (Buf_size - bv).
Proof using . intros v value bv Hv Ev Hbv. replace (0 - bv + 16) with (16 - bv) by lia. apply srl_eq; assumption. Qed.

(* [comment removed for export] *)
Lemma szwrap16_mod : forall x, 0 <= x < 2 ^ 16 -> (szwrap 16 x) mod 2 ^ 16 = x.
Proof using . intros x Hx. rewrite (szwrap_eqm 16 x) by lia. apply Z.mod_small. exact Hx. Qed.

(* [comment removed for export] *)
Lemma pb_mod16 : forall t i, (pb t i) mod 2 ^ 16 = (arr_get t i) mod 2 ^ 16.
Proof using . intros. unfold pb. apply Z.mod_mod. lia. Qed.
Lemma pb_wrap16 : forall t i, pb t i = wrap16 (arr_get t i).
Proof using . intros. unfold pb. rewrite wrap16_mod'. reflexivity. Qed.
Lemma pb_small : forall t i, 0 <= arr_get t i < 65536 -> pb t i = arr_get t i.
Proof using . intros t i H. unfold pb. apply Z.mod_small. exact H. Qed.

(* [comment removed for export] *)
Lemma land_255_wb : forall (A : arr) i, Z.land (arr_get A i) 255 = wb A i.
Proof using . intros A i. unfold wb. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. reflexivity. Qed.

Lemma sym_dist_eq : forall s sx,
  sym_dist s sx = wb (ds_pending_buf s) (ds_lit_bufsize s + sx) + wb (ds_pending_buf s) (ds_lit_bufsize s + sx + 1) * 2 ^ 8.
Proof using .
  intros s sx. unfold sym_dist, sym_d0, sym_d1, sym_buf_get. rewrite !land_255_wb.
  rewrite Z.shiftl_mul_pow2 by lia. rewrite <- Z.add_assoc. reflexivity.
Qed.

Lemma sym_lc_eq : forall s sx, PBB s -> 0 <= ds_lit_bufsize s + sx + 1 + 1 < arr_len (ds_pending_buf s) ->
  sym_lc s sx = wb (ds_pending_buf s) (ds_lit_bufsize s + sx + 1 + 1).
Proof using .
  intros s sx HP Hi. unfold sym_lc, sym_buf_get.
  replace (ds_lit_bufsize s + (sx + 1 + 1)) with (ds_lit_bufsize s + sx + 1 + 1) by lia.
  symmetry. apply wb_get; [exact HP | exact Hi].
Qed.

Lemma sym_dist_range : forall s sx, 0 <= sym_dist s sx < 65536.
Proof using .
  intros s sx. rewrite sym_dist_eq.
  pose proof (wb_range (ds_pending_buf s) (ds_lit_bufsize s + sx)).
  pose proof (wb_range (ds_pending_buf s) (ds_lit_bufsize s + sx + 1)). lia.
Qed.

(* [comment removed for export] *)
Lemma lor_shl8 : forall a b, 0 <= a < 256 -> 0 <= b -> Z.lor (b * 2 ^ 8) a = a + b * 2 ^ 8.
Proof using .
  intros a b Ha Hb. rewrite <- Z.shiftl_mul_pow2 by lia. rewrite Z.lor_comm.
  rewrite <- Z.lxor_lor.
  - rewrite <- Z.add_nocarry_lxor; [reflexivity|].
    apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.bits_0.
    destruct (Z_lt_le_dec n 8) as [C|C].
    + rewrite (Z.shiftl_spec_low b 8 n C). apply andb_false_r.
    + rewrite (Z.bits_above_log2 a n); [reflexivity | lia |].
      apply (Z.le_lt_trans _ (Z.log2 255)); [apply Z.log2_le_mono; lia | cbn; lia].
  - apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.bits_0.
    destruct (Z_lt_le_dec n 8) as [C|C].
    + rewrite (Z.shiftl_spec_low b 8 n C). apply andb_false_r.
    + rewrite (Z.bits_above_log2 a n); [reflexivity | lia |].
      apply (Z.le_lt_trans _ (Z.log2 255)); [apply Z.log2_le_mono; lia | cbn; lia].
Qed.

(* [comment removed for export] *)
Lemma forallb_seq_spec : forall (P : Z -> bool) n,
  forallb P (map Z.of_nat (seq 0 n)) = true -> forall c, 0 <= c < Z.of_nat n -> P c = true.
Proof.
  intros P n H c Hc. rewrite forallb_forall in H. apply H. apply in_map_iff.
  exists (Z.to_nat c). split; [lia|]. apply in_seq. lia.
Qed.
Lemma extra_lbits_zero_iff : forall c, 0 <= c < 29 ->
  (arr_get extra_lbits_a c =? 0) = ((c <? 8) || (c =? 28)).
Proof.
  intros c Hc.
  pose proof (forallb_seq_spec (fun c => Bool.eqb (arr_get extra_lbits_a c =? 0) ((c <? 8) || (c =? 28))) 29
                ltac:(vm_compute; reflexivity) c Hc) as H.
  cbn beta in H. apply Bool.eqb_prop in H. exact H.
Qed.
Lemma extra_dbits_zero_iff : forall c, 0 <= c < 30 ->
  (arr_get extra_dbits_a c =? 0) = (c <? 4).
Proof.
  intros c Hc.
  pose proof (forallb_seq_spec (fun c => Bool.eqb (arr_get extra_dbits_a c =? 0) (c <? 4)) 30
                ltac:(vm_compute; reflexivity) c Hc) as H.
  cbn beta in H. apply Bool.eqb_prop in H. exact H.
Qed.
(* [comment removed for export] *)
Lemma base_length_le : forall lc, 0 <= lc < 256 ->
  0 <= lc - arr_get base_length_a (arr_get length_code_a lc) < 256.
Proof using .
  intros lc Hlc.
  pose proof (forallb_seq_spec
                (fun lc => (0 <=? lc - arr_get base_length_a (arr_get length_code_a lc))
                           && (lc - arr_get base_length_a (arr_get length_code_a lc) <? 256)) 256
                ltac:(vm_compute; reflexivity) lc Hlc) as H.
  cbn beta in H. apply andb_prop in H as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
End FXG.
Ltac tab_range :=
  lazymatch goal with
  | |- 0 <= wb _ _ < _ => apply wb_range
  | |- 0 <= pb _ _ < _ => apply pb_range
  | |- 0 <= arr_get length_code_a _ < _ => apply length_code_bound
  | |- 0 <= arr_get dist_code_a _ < _ => apply dist_code_bound
  | |- 0 <= arr_get extra_lbits_a _ < _ => apply extra_lbits_bound
  | |- 0 <= arr_get base_length_a _ < _ => apply base_length_bound
  | |- 0 <= arr_get extra_dbits_a _ < _ => apply extra_dbits_bound
  | |- 0 <= arr_get base_dist_a _ < _ => apply base_dist_bound
  end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.


(* [comment removed for export] *)
End FXG.
Ltac tab_bound :=
  lazymatch goal with
  | |- 0 <= arr_get ?tt ?i < _ =>
      first [ pose proof (length_code_bound i) | pose proof (dist_code_bound i)
            | pose proof (extra_lbits_bound i) | pose proof (base_length_bound i)
            | pose proof (extra_dbits_bound i) | pose proof (base_dist_bound i) ];
      lazymatch goal with H : 0 <= arr_get tt i < _ |- _ => lia end
  end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.


(* [comment removed for export] *)
End FXG.
Ltac cb_read :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      lazymatch v with
      | pb ?tt ?i =>
          match goal with H : cells sg m ?P 4 2%nat ?len (arr_get tt) |- _ =>
            eapply (pb_read4m sg m P len tt i a H); [lia | lia] end
      | wb ?d ?i =>
          match goal with H : cells sg m ?P 1 1%nat ?len (arr_get d) |- _ =>
            eapply (wb_read1m sg m P len d i a H); [lia | lia] end
      | arr_get length_code_a ?i =>
          match goal with H : cells sg m ?P 1 1%nat _ (arr_get length_code_a) |- _ =>
            eapply (bytes_read_at sg m P _ (arr_get length_code_a) i a _ H); [lia | tab_bound | lia | reflexivity] end
      | arr_get dist_code_a ?i =>
          match goal with H : cells sg m ?P 1 1%nat _ (arr_get dist_code_a) |- _ =>
            eapply (bytes_read_at sg m P _ (arr_get dist_code_a) i a _ H); [lia | tab_bound | lia | reflexivity] end
      | arr_get ?tt ?i =>
          match goal with H : cells sg m ?P 4 4%nat _ (arr_get tt) |- _ =>
            eapply (u32_read_at sg m P _ (arr_get tt) i a _ H); [lia | tab_bound | lia | reflexivity] end
      end
  end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Record CBH (F : franges) (mem0 mem : word -> option byte) (S : Z) (p : ds_ptrs) (PBL : Z)
       (ds : deflate_state) (ra : word) (sp : Z) (LT DT : Z) (lfc ldl dfc ddl : arr) : Prop := {
  cbh_ret : ret_ok ra;
  cbh_L : BRH F S p PBL;
  cbh_fr : call_frame F mem S (p_pending_buf p) PBL sp 48;
  cbh_br : BR6p F mem0 S p PBL mem ds;
  cbh_rod : trees_rod_clear6p mem;
  cbh_ok : compress_block_ok PBL ds lfc ldl dfc ddl;
  (* [comment removed for export] *)
  cbh_T : forall m s', BR6p F mem0 S p PBL m s' ->
    (forall t, tree_fc s' t = tree_fc ds t) -> (forall t, tree_dl s' t = tree_dl ds t) -> trees_rod_clear6p m ->
    cells DPImg.psegs m LT 4 2 286 (arr_get lfc) /\ cells DPImg.psegs m (LT + 2) 4 2 286 (arr_get ldl)
    /\ cells DPImg.psegs m DT 4 2 30 (arr_get dfc) /\ cells DPImg.psegs m (DT + 2) 4 2 30 (arr_get ddl);
  cbh_LT : 0 <= LT /\ LT + 1144 <= 2 ^ 63;
  cbh_DT : 0 <= DT /\ DT + 120 <= 2 ^ 63;
  (* [comment removed for export] *)
  cbh_sn : 0 <= ds_sym_next ds /\ ds_sym_next ds + 3 < 2 ^ 31;
  cbh_LB : 0 <= ds_lit_bufsize ds < 2 ^ 32;
  cbh_PBL : 0 < PBL }.

Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp : Z).
Variables (LT DT : Z) (lfc ldl dfc ddl : arr).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation LB := (ds_lit_bufsize ds).
Local Abbreviation sn := (ds_sym_next ds).
Local Abbreviation SP := (sp - 48).
Local Abbreviation BRm := (BR6p F mem0 S p PBL).

Hypothesis HH : CBH F mem0 mem S p PBL ds ra sp LT DT lfc ldl dfc ddl.

Let Hret : ret_ok ra := cbh_ret _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HLb : BRH F S p PBL := cbh_L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hcf : call_frame F mem S PB PBL sp 48 := cbh_fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HBR0 : BRm mem ds := cbh_br _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRC0 : trees_rod_clear6p mem := cbh_rod _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hok : compress_block_ok PBL ds lfc ldl dfc ddl := cbh_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HT := cbh_T _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HLT : 0 <= LT /\ LT + 1144 <= 2 ^ 63 := cbh_LT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HDT : 0 <= DT /\ DT + 120 <= 2 ^ 63 := cbh_DT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hsn : 0 <= sn /\ sn + 3 < 2 ^ 31 := cbh_sn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HLBr : 0 <= LB < 2 ^ 32 := cbh_LB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HPBL : 0 < PBL := cbh_PBL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hsp : 48 <= sp <= 2 ^ 63 := proj1 Hcf.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition PURE (s : deflate_state) : Prop :=
  PBB s /\ BINV PBL s
  /\ (forall t, tree_fc s t = tree_fc ds t) /\ (forall t, tree_dl s t = tree_dl ds t)
  /\ ds_lit_bufsize s = LB /\ ds_sym_next s = sn /\ arr_len (ds_pending_buf s) = PBL.

(* [comment removed for export] *)
Definition GI : franges := [(S, 5968); (PB, PBL)].

Definition CI (m0 m : word -> option byte) (s : deflate_state) : Prop :=
  BRm m s /\ trees_rod_clear6p m /\ PURE s /\ agree_out GI m0 m.

(* [comment removed for export] *)
Lemma PURE_send : forall s v l, PURE s -> 0 <= l <= 16 -> sb_room PBL s l -> PURE (send_bits s v l).
Proof using HDT HLBr HLT Hsn Hsp.
  intros s v l (P1 & P2 & P3 & P4 & P5 & P6 & P7) Hl Hr. unfold PURE.
  split.
  { unfold PBB in *. unfold send_bits, put_short, put_byte. destruct (Buf_size - l <? ds_bi_valid s); dsred; [|exact P1].
    rewrite !arr_len_set. intros i Hi. rewrite !arr_get_set.
    destruct (_ && _); [apply wrap8_range|]. destruct (_ && _); [apply wrap8_range|]. apply P1. exact Hi. }
  split; [apply send_bits_BINV; assumption|].
  split; [intros t; rewrite sb_tree_fc; apply P3|]. split; [intros t; rewrite sb_tree_dl; apply P4|].
  pose proof (sb_pbl s v l) as E. rewrite send_bits_shape in E |- *. cbn [upd4] in E |- *. dsred. rewrite E. tauto.
Qed.

(* [comment removed for export] *)
Definition KREGS (R : bvmap 5 word) : Prop :=
  getr R 10 = zw S /\ getr R 13 = zw (S + 5888) /\ getr R 11 = zw LT /\ getr R 12 = zw DT
  /\ getr R 15 = zw 16 /\ getr R 5 = zw 65535 /\ getr R 6 = zw AddrP.d__length_code /\ getr R 16 = zw (2 ^ 64 - 20)
  /\ getr R 17 = zw 257 /\ getr R 7 = zw 4 /\ getr R 2 = zw SP.
Definition KP : list (Z * expr) :=
  [(10, EVar 32); (13, EAdd (EVar 32) (ELit 5888)); (11, EVar 37); (12, EVar 38);
   (15, ELit 16); (5, ELit 65535); (6, ELit AddrP.d__length_code); (16, ELit (2 ^ 64 - 20)); (17, ELit 257); (7, ELit 4);
   (2, EVar 44)].

(* [comment removed for export] *)
Definition RBr (r : reg) (R : bvmap 5 word) (s : deflate_state) : Prop :=
  (bv_unsigned (getr R r)) mod 2 ^ 16 = ds_bi_buf s.

Definition CLOB : list reg := [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv.
(* [comment removed for export] *)
Definition CLOBI : list reg := [5; 6; 7; 8; 9; 11; 12; 13; 14; 15; 16; 17; 18; 19; 20; 21; 28; 29; 30; 31]%bv.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition cbF (A : arr) (f : nat) (x : Z) : Z :=
  match f with
  | 0%nat => wb A x
  | 1%nat => pb lfc x | 2%nat => pb ldl x | 3%nat => pb dfc x | 4%nat => pb ddl x
  | 5%nat => arr_get length_code_a x | 6%nat => arr_get dist_code_a x
  | 7%nat => arr_get extra_lbits_a x | 8%nat => arr_get base_length_a x
  | 9%nat => arr_get extra_dbits_a x | _ => arr_get base_dist_a x
  end.

Definition FBc : list (nat * Z) :=
  [(0%nat, 256); (1%nat, 65536); (2%nat, 65536); (3%nat, 65536); (4%nat, 65536);
   (5%nat, 29); (6%nat, 30); (7%nat, 6); (8%nat, 259); (9%nat, 14); (10%nat, 24577)].

Definition cbC : cfg :=
  CFG FBc [] [EVar 1%nat]
      [(addr! (AddrP.f_compress_block + 0x6c)); (addr! (AddrP.f_compress_block + 0xb4)); (addr! (AddrP.f_compress_block + 0x144)); (addr! (AddrP.f_compress_block + 0x1d0)); (addr! (AddrP.f_compress_block + 0x26c)); (addr! (AddrP.f_compress_block + 0x280)); (addr! (AddrP.f_compress_block + 0x318)); (addr! (AddrP.f_compress_block + 0x60)); (addr! (AddrP.f_compress_block + 0x3b8))] [].

Definition VB : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 32); (36%nat, 17);
   (37%nat, 2 ^ 63); (38%nat, 2 ^ 63); (39%nat, 256); (40%nat, 32768); (41%nat, 2 ^ 31 - 3);
   (42%nat, 2 ^ 31); (43%nat, 30); (44%nat, 2 ^ 63); (45%nat, 2 ^ 64); (46%nat, 512); (47%nat, 65536);
   (48%nat, 2 ^ 64); (49%nat, 2 ^ 64); (50%nat, 2 ^ 64); (51%nat, 2 ^ 64); (52%nat, 2 ^ 64); (53%nat, 2 ^ 64)].

(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac nf := cbn [cbF].

Local Ltac side_closer :=
  try solve [ assumption
            | nf; first [ assumption | lia
                        | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia); lia ]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; nf; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | nf; cb_read
            | nf; symex_read_auto
            | nf; symex_store_auto
            | nf; symex_sok_auto
            | intros; nf; tab_range ].

(* [comment removed for export] *)
Local Ltac run fuel dirs rds pins pv A :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPImg.psegs cbC fuel dirs rdv pinsv vbv NoRegions pv NoVals (cbF A) F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run_dbg fuel dirs rds pins pv :=
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex_dbg DPImg.psegs cbC fuel dirs rdv pinsv vbv NoRegions pv (mkst regs pc m s6p_rom)
  end.

(* [comment removed for export] *)
Local Ltac open_br HB HRC HP :=
  let P1 := fresh "Ppb" in let P2 := fresh "Pbinv" in let P3 := fresh "Pfc" in let P4 := fresh "Pdl" in
  let P5 := fresh "PLB" in let P6 := fresh "Psn" in let P7 := fresh "Plen" in
  pose proof HP as HP'; destruct HP' as (P1 & P2 & P3 & P4 & P5 & P6 & P7); unfold PBB in P1;
  let Hbv := fresh "Hbv" in let Hbb := fresh "Hbb" in let Hpd := fresh "Hpd" in
  pose proof P2 as HBI'; destruct HBI' as (Hbv & Hbb & Hpd);
  let HS' := fresh "HS'" in let HPB' := fresh "HPB'" in let HD := fresh "HD" in
  pose proof HLb as HL'; destruct HL' as (HS' & HPB' & HD & _); unfold dsl_SIZE in HS', HD;
  let MS := fresh "MS" in let MP := fresh "MP" in let Hsc := fresh "Hsc" in
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & _ & _ & _ & _ & MS & MP & _); unfold mapped, dsl_SIZE in MS, MP;
  let Csn := fresh "Csn" in let Csb := fresh "Csb" in
  pose proof (dsl_sym_next _ _ _ _ _ _ _ _ Hsc) as Csn; pose proof (dsl_sym_buf _ _ _ _ _ _ _ _ Hsc) as Csb;
  dsred in Csn; dsred in Csb; try rewrite P6 in Csn; try rewrite P5 in Csb; clear Hsc;
  let C40 := fresh "C40" in let C16 := fresh "C16" in let C5936 := fresh "C5936" in let C5940 := fresh "C5940" in
  let Cpb := fresh "Cpb" in
  destruct (BR_cells _ _ _ _ _ _ _ _ _ _ _ HB) as (C40 & C16 & C5936 & C5940 & Cpb); dsred in C40; dsred in C5936; dsred in C5940; dsred in Cpb;
  let TL1 := fresh "TL1" in let TL2 := fresh "TL2" in let TD1 := fresh "TD1" in let TD2 := fresh "TD2" in
  destruct (HT _ _ HB P3 P4 HRC) as (TL1 & TL2 & TD1 & TD2);
  let Hsp' := fresh "Hsp'" in pose proof Hsp as Hsp';
  let HLT' := fresh "HLT'" in pose proof HLT as HLT';
  let HDT' := fresh "HDT'" in pose proof HDT as HDT';
  let RODS := fresh "RODS" in let RODP := fresh "RODP" in
  pose proof (proj1 (mapped_rod_apart R6p _ _ S 5968 trod_ok6p HRC MS ltac:(lia) ltac:(lia))) as RODS;
  pose proof (proj1 (mapped_rod_apart R6p _ _ (p_pending_buf p) PBL trod_ok6p HRC MP ltac:(lia) ltac:(lia))) as RODP;
  cbn [tr_lo tr_hi R6p] in RODS, RODP;
  let Tlc := fresh "Tlc" in let Tdc := fresh "Tdc" in let Txl := fresh "Txl" in let Tbl := fresh "Tbl" in
  let Txd := fresh "Txd" in let Tbd := fresh "Tbd" in
  pose proof (length_code_cells R6p _ _ trod_ok6p HRC) as Tlc; pose proof (dist_code_cells R6p _ _ trod_ok6p HRC) as Tdc;
  pose proof (extra_lbits_cells R6p _ _ trod_ok6p HRC) as Txl; pose proof (base_length_cells R6p _ _ trod_ok6p HRC) as Tbl;
  pose proof (extra_dbits_cells R6p _ _ trod_ok6p HRC) as Txd; pose proof (base_dist_cells R6p _ _ trod_ok6p HRC) as Tbd;
  cbn [tr_length_code tr_dist_code tr_extra_lbits tr_base_length tr_extra_dbits tr_base_dist R6p] in Tlc, Tdc, Txl, Tbl, Txd, Tbd.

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
            | rewrite ?length_Z_to_le_bytes; unfold GI;
              first [ apply sub_franges_here; cbn; lia | apply sub_franges_later; apply sub_franges_here; cbn; lia ] ]);
  exact HAG.

Local Ltac kregs HR Hfr :=
  unfold KREGS; repeat split;
  lazymatch goal with |- getr ?R ?r = _ =>
    first [ rewrite (Hfr r eq_refl); assumption
          | let A := fresh "A" in symex_reg HR r as A; rewrite A;
            first [ reflexivity | f_equal; lia
                  | lazymatch goal with |- zw ?a = zw ?b =>
                      lazymatch isZcst a with true => lazymatch isZcst b with true =>
                        apply bv_eq; vm_compute; reflexivity end end end ] ]
  end.

(* [comment removed for export] *)
Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A; nf;
            first [reflexivity | f_equal; lia | f_equal; f_equal; lia | f_equal; repeat (rewrite (szwrap_small 32) by lia); lia
                  | rewrite zw_u; assumption ] end
        | idtac ].
Local Ltac regs_of HR Hfr := repeat split; reg1 HR Hfr.

(* [comment removed for export] *)
Local Ltac vcongr := first [ reflexivity | apply pb_mod16 | apply szwrap32_mod16 | rewrite szwrap32_mod16; reflexivity
                           | rewrite Z.mod_mod by lia; reflexivity
                           | rewrite szwrap32_mod16, wrap32_mod, mod_pow2_mod_pow2 by lia; reflexivity ].
Local Ltac vwrap := first [ reflexivity | apply pb_wrap16 | symmetry; apply wrap16_id; lia
                          | rewrite wrap16_mod'; reflexivity | rewrite wrap16_mod', szwrap32_mod16; reflexivity
                          | rewrite wrap16_mod', wrap32_mod, mod_pow2_mod_pow2 by lia; reflexivity ].
Local Ltac vrange := first [ apply pb_range | lia | apply Z.mod_pos_bound; lia ].
(* [comment removed for export] *)
Local Ltac rbm := first [ assumption | apply szwrap16_mod; assumption | apply szwrap16_mod; lia ].

(* [comment removed for export] *)
Local Ltac st_flush vnorm :=
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); st_eq;
  [ vnorm; f_equal;
    [ f_equal; [lia | apply byte0_eq; unfold sb_nb; eapply nb_eqm2; [lia | rbm | vnorm; vcongr]]
    | lia
    | apply byte1_eq2; unfold sb_nb; eapply nb_eqm2; [lia | rbm | vnorm; vcongr] ]
  | lia
  | first [reflexivity | vnorm; apply srl_eq'; [vrange | vwrap | lia]]
  | first [reflexivity | vnorm; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; lia] ].
(* [comment removed for export] *)
Local Ltac rb_flush r HR vnorm :=
  unfold RBr; let A := fresh "A" in symex_reg HR r as A; rewrite A, u_zw, mod_pow2_mod_pow2 by lia;
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); rewrite upd4_bi_buf;
  vnorm; apply srl_eq'; [vrange | vwrap | lia].
Local Ltac bv_flush r HR vnorm :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid;
  vnorm; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; lia.
(* [comment removed for export] *)
Local Ltac st_keep vnorm :=
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); st_eq;
  [ reflexivity
  | reflexivity
  | first [reflexivity | vnorm; unfold sb_nb; eapply nb_eqm2; [lia | rbm | vnorm; vcongr]]
  | first [reflexivity | vnorm; repeat (rewrite (szwrap_small 32) by lia); lia] ].
Local Ltac rb_keep r HR vnorm :=
  unfold RBr; let A := fresh "A" in symex_reg HR r as A; rewrite A, u_zw, mod_pow2_mod_pow2 by lia;
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); rewrite upd4_bi_buf;
  vnorm; unfold sb_nb; eapply nb_eqm2; [lia | rbm | vnorm; vcongr].
Local Ltac bv_keep r HR vnorm :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid;
  vnorm; repeat (rewrite (szwrap_small 32) by lia); lia.
Local Ltac pure_fin HP := first [exact HP | apply PURE_send; [exact HP | lia | unfold sb_room, Buf_size; intros; lia]].

(* [comment removed for export] *)
Local Ltac site_fin Hms HR Hfr HB HRC HP HAG MS MP tst tregs :=
  lazymatch type of Hms with
  | msteps _ _ (mkst ?R _ ?M _) =>
      br_fwd HB M;
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ split; [eapply BR_eqst; [exact HB2|]; clear HB2; tst
                        | split; [ apply (trees_rod_clear_wr R6p _ _ HRC); wr_tower MS MP
                                 | split; [pure_fin HP | ag_tower HAG] ] ]
                 | tregs ]
      end
  end.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma lit_site : forall regs m0 m s sx lc,
  CI m0 m s -> 0 <= lc < 256 -> 0 <= sx /\ sx + 3 < 2 ^ 31 ->
  sb_room PBL s (arr_get ldl lc) -> 0 <= arr_get ldl lc <= 15 ->
  KREGS regs -> getr regs 14 = zw sx -> getr regs 31 = zw lc ->
  let s2 := send_bits s (arr_get lfc lc) (arr_get ldl lc) in
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_compress_block + 0x144)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_compress_block + 0x60)) : word) m' s6p_rom)
    /\ CI m0 m' s2
    /\ (KREGS R /\ getr R 14 = zw sx /\ getr R 28 = zw (ds_bi_valid s2)
        /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r)).
Proof using HDT HLBr HLT HLb HPBL HT Hsn Hsp.
  intros regs m0 m s sx lc (HB & HRC & HP & HAG) Hlc Hsx Hroom Vdl HK P14 P31. cbv zeta.
  open_br HB HRC HP.
  destruct HK as (P10 & P13 & P11 & P12 & P15 & P5 & P6 & P16 & P17 & P7 & P2).
  assert (Edl : pb ldl lc = arr_get ldl lc) by (apply pb_small; lia).
  unfold sb_room, Buf_size in Hroom.
  destruct (Z.ltb_spec (16 - arr_get ldl lc) (ds_bi_valid s)) as [CF|CF];
    [specialize (Hroom ltac:(unfold Buf_size; lia))|].
  - run 80%nat [false]
        [RVal (EApp1 1 (EVar 39)); RVal (EApp1 2 (EVar 39)); RVal (EVar 36); RVal (EVar 47); RVal (EVar 34); RVal (EVar 33)]
        (KP ++ [(14, EVar 41); (31, EVar 39)])
        [S; PB; ds_pending s; LB; ds_bi_valid s; LT; DT; lc; 0; sx; sn; 0; SP; 0; 0; ds_bi_buf s] (ds_pending_buf s).
    site_fin Hms HR Hfr HB HRC HP HAG MS MP ltac:(st_flush nf)
      ltac:(split; [kregs HR Hfr|]; split; [reg1 HR Hfr|]; split; [bv_flush (28%bv : reg) HR nf | fr_weak Hfr]).
  - run 80%nat [true]
        [RVal (EApp1 1 (EVar 39)); RVal (EApp1 2 (EVar 39)); RVal (EVar 36); RVal (EVar 47)]
        (KP ++ [(14, EVar 41); (31, EVar 39)])
        [S; PB; ds_pending s; LB; ds_bi_valid s; LT; DT; lc; 0; sx; sn; 0; SP; 0; 0; ds_bi_buf s] (ds_pending_buf s).
    site_fin Hms HR Hfr HB HRC HP HAG MS MP ltac:(st_keep nf)
      ltac:(split; [kregs HR Hfr|]; split; [reg1 HR Hfr|]; split; [bv_keep (28%bv : reg) HR nf | fr_weak Hfr]).
Qed.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma lt_blk : forall regs m0 m s sx,
  CI m0 m s -> 0 <= sx /\ sx + 3 < 2 ^ 31 ->
  KREGS regs -> getr regs 14 = zw sx -> getr regs 28 = zw (ds_bi_valid s) ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_compress_block + 0x60)) : word) m s6p_rom)
           (mkst R (if sx + 3 <? sn then ((waddr! (AddrP.f_compress_block + 0x6c)) : word) else ((waddr! (AddrP.f_compress_block + 0x3b8)) : word)) m s6p_rom)
    /\ KREGS R /\ getr R 14 = zw (sx + 3) /\ getr R 28 = zw (ds_bi_valid s)
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using HDT HLBr HLT HLb HPBL HT Hsn Hsp.
  ltac2:(KReplay.run1z (kr_t_CompressBlk6_1p ()) [] "#-Tap%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005TS1Cg0062f3f2f1O3g007PS1Dg007kS1Eg0092S1Fg00:?S1G!tj-1!s+1!s%2!sM/!u<&HO1S1IO1S1JO1!s$,S1K!s5/!s9%LQ!t:6!s/%KO1S1M!sW3NQ!tk9!sO4Op,1Fp,4mem0p,1Sp,1pp,3PBLf3f2O;Q!us$:]S1Pf3O1!s5%<<S1Qf2O1g00=\S1Rg00>iS1Sf4f3O3O2O2!sO%@GS1Tg00@cS1Uf2O2g00AAS1Vg00A]S1Wf2!tw$!v4,X!sJ$B:S1Y!u9'!s@&Z!sP'!s%+!s?&[O1S1\O1S1]O1S1^O2S1_O!t;%BWS1`f7!tx$D8S1a!y-%DRS1bf8g00EYS1cQ15!t;'!ss$dO1S1eg00F<S1fO3S1g!st$FXS1hf4O1O3Q!sq$Q1bf9Q!sg0d!tc%iQ!s_%jO2Q1hg00GbS1kf6!w>$3g00IDS1lQ1>!s%$Dg00I^S1mQ!yr$JgS1np,2fxf;!t+$<!x=-!yg2!s882Q!|_%oO1S1pO1S1qO1S1r!xj1s!s51t!u%&uf9g00KnS1vO5Q!tW'0g00M?S1w!v`%M_S1xQ1Wf7Q1XO2S1yg00N<S1zp,2dsO1O2!u04!ty+!tG2{!tG&|!ub7!uY5!s2%!uB0!sv1}!sv&~n010!s#$20000f9Q1vO5O3Q1DQ1`f0!{5$!x7,0Q1gO2S20Q1hQ1y!xT%!sF1jO2S21!sF$kf8!t>$3Q16Q15O1S22!sR$wg00O^S23!vQ$PkS24!yS$RLS25O3S26!sy,2f1O2S27Q1bf=f1O2O3!#4G$i201rpB1120O2!s$%i211RpB0121O2!sL%!s+5f0Q1EQ1FQ1LQ1NQ!~=?5f4!~=$Q1Pf6!v%&Qf5O1Q1RQ1Sf7f6!~%+Q1Pf7!sJ+6!sJ+8f7O3!sH&TQ1Uf6O2S28Q1VQ1Wf6!y1$Q!}C%Q1`f;O1!ur,<!w5$Q1h!vg$!|_-=Q!|D&Q1kf:!w''!|:,Q!|5$!zW+?Q1uf=Q!zk1Q!zf$Q!za%;!za%29Q!z\0|Q!y84=!y8>!y-%29!y-1!x|+<!tw&22Q!xP+!xG%A!xG/!xB1!x=GPf9!w@+9!w@+;f:!w@+Qf:!s>+<f;!tm&!wV$:O2!wS&:!wS3?!wS/@!{b&:Q1h!uA$!wV-A!wV/>!wVDCQ1ufA!wV??!wV&;!wVDA!wVE;!wV:@!wV<E!wVaQf<!w4+?f>!w4/=!w4+=!w43B!w4/C!{a+?!w11D!w1/A!u8%f5Q1Q!sf%Dg00RlS2<fC!s5'TGS2=!~0&CO!#<e%U_S2>Q1ag00W?S2?g00XSS2@fDf0O2Q2@!w<$f0O2S2AO3i221t!v#$!yf$!sa$Q!s\$Z1S2B!s\'B!s\-C!v^$!sW&1aQ1Cg00[OS2D!ti$2D!xF'!wa+CQ1z!u,%z!sB-!s`&]4S2E!s1%^LS2FfCO1O2!uM%!#43$!s$%!z5>HQ1ufF!z5?D!z5&G!z5DF!z5EG!z5:E!z5<J!z5Ef0Q2<fE!t=%!xE+FO!w]0Q2@fG!wX%A!wL/!sF,B!sF'!wl5Q2DfF!wg>F!wg7Q!wb$Q2FfF!w];!t}-G!t}5H!t}BH!t}?G!t}>G!t}AG!t}7!yZ>LQ1ufJ!yZ?H!yZ&H!yZDJ!yZEH!yZ:I!yZ<N!yZI!wQ'I!wQ5K!wQBK!wQ?J!wQ>J!wQAJ!wQ9!tk1L!tkBL!tk?K!tk>K!tkAK!tk5!y<>PQ1ufN!y<?L!y<&I!y<DN!y<EI!y<:M!y<<R!y<I!w?-N!w?BO!w??N!w?>N!w?AN!w?7!tI1P!tI?O!tI>O!tIAO!tI3!x`>TQ1ufR!x`?P!x`&J!x`DR!x`EJ!x`:Q!x`<V!x`RBfR!vu?R!vu>R!vuAR!vu5!t#-S!t#>S!t#AS!t#1!wt>XQ1ufV!wt?T!wt&K!wtDV!wtEK!wt:U!wt<Z!wtH!vS+U!vS>V!vSAV!vS3!sa-W!saAW!sa/!w4>\Q1ufZ!w4?X!w4&L!w4DZ!w4EL!w4:Y!w4<^!w4N1zfY!v5AZ!v5/fA!#<Z+[!v}&!#J&%Q1kf\!u_%T!s2&Q1GQ19O1S2M!|#+!sT&g00`1S2N!sY'VQ!s2%Q1YQ1ZQ2MO2S2O!s\+!sY&aQS2P!t4,!s2%!tj&!#:cBaQ1uf_!w}?]!w}&Q!w}D_!w}EQ!w}:^!w}<c!w}I!w5-^!w5-^O1Q!w,5Q2Nf_!w$-_O1Q!vu2Q2P!sI'T!s2&!vp1!st1`!st-`!st9`!st-`!st/!wd>eQ1ufc!wd?a!wd&R!wdDc!wdER!wd:b!wd<g!wdQ2N!sr$!vH'b!vH9c!vH-c!vH/p,3HLbg00c2!#]f$!#]_-O4!w[/p,1SO2S2S!s5$Wp,1Sg00d:S2TO2S2U!|`&!#gq%]O1S2VO1S2WO2S2XO2O2S2Y!sw/g00eHS2Zp,1pO1O2S2[!t%%Q!s:'!tv'S2\Q2!w[$]O2S2^!#T:$f[S2_!uK$U!sX+!u\&\!t{%O2S2`!sS%g5S2ap,1F!u1&!tv$q!tE%b!s3$8O1S2c!wt%!sQ5!#g<:!s2%4O1S2!#hn$2eO1S2f!xN$1S2g!s/%!t7%hQ1Z!t/A1Q!sX1i!sB$7O1S2jO3!s]'!v>2!#Cf%S2kO2S2lO2S2m!{i>jQ1ufh!{i?f!{i&n!{iDh!{iEn!{i:g!{i<l!#BRHYQ2m!vj$^Q2l!uf>nQ1ufl!uf?j!uf&o!ufDl!ufEo!uf:k!uf<p!ufI!u]%DQ2`Q2k!uf>rQ1ufp!uf?n!uf&p!ufDp!ufEp!uf:o!uf<t!ufI`Q2kg00hD!#k<HrfqflO<!~M%iOS2q!s^/fr!sU'fqO8!sK%j`S2rQ1F!sB%fqO4!s>%l0S2sfqO!#a?%mMS2t!sM'p!sM&Q1R!tY-fr!uy$g00n\S2u!sw%Q2T!~K&ufr!}j4!#rK$ofS2v!v;$A!sq'0O1g010?S2wQ1@O1S2xO3O1S2yQ!sQ'!v`$1Q!s?%!ve%i231x!vj$!#\+,O!#O\&!v%1s!v%+r!v%$Q!u|%!s=$fr!uU%2sfr!x[%!ur%s!sV&!ur6s!u\+s!um3s!um7Q!u@/u!u@4!u;5!{R>wQ1ufu!{R?s!{R&z!{RDu!{REz!{R:t!{R<y!{RI!wg1u!wg+t!wg/v!wg$u!wg+u!wg/v!sV$u!wg7v!wV+v!wg3v!wgDx!wgH!tq'w!tq$v!tq+v!tq/w!tq$v!tq7w!t`+w!tq3w!tqDy!tqD!yX>{Q1ufy!yX?w!yX&{!yXDy!yXE{!yX:x!yX<}!yXI!wE$y!wE$x!wE+y!wE/z!wE$y!wE7z!w4+z!wE3z!wED|!wEF!t\$z!t\/{!t\$z!t\7{!tK+{!t\3{!t\D}!t\B!xy=p+01@Q1uf}!x|?{!x|&|!x|D}!x|E|!x|:|!x|;p+01B!y#Isf|!w6/~!w6$}!w67~!v}+~!w63~!w6Cp+01A!w9D!tS&!w$$!tV$~!tV6!sD$!tH'!sQ'!t\/!wg%!t_FB!t_@!xpADQ1!t7$B!xs>!y@&!xv$}!xvC!ss,!xy@}!xy9!v~$!x|?F!x|I!wE'Bp,1p!s{%!wH9C!w4/C!wH6C!wHGE!wHB!tG6D!t3/D!tG6D!tGGF!tG>!xgAH!xg&F!xgB!#{3&~!xgG!#{6E~!xg=E!xg?!#{<H!w,4F!vq/G!w,6G!w,GI!w,@!sq'H!t,6H!t,GJ!t,<!x2AL!x2&J!x2B!#yc%30!x2G!#yfD30!x2=I!x2?!#ylI!uJ%!vk6K!vkGM!vk>!so'L!soGN!so:!wZAP!wZ&N!wZB!#x%%31!wZG!#x+D31!wZ=M!wZ?R!wZNN!vUGQ!vU:g010a!#R:/+01P!#Iq&p+01OfIO9g0123S32!#7g%P!#[{6!#\~'2fO1S33O1S34!#\6'1S35O2S36g013;S37Q!s%'g013ZS3!$N>$39O1S3:O1S3;Q1z!tO$O1O5g0149!tv3Q!tv/PfJO9Q!tq+Q!#^w9!ta1<O2S3=Q!t\-Q3;O1S3>O1S3?O1S3@O1S3A!#aH-Q2D!t?$O1O2!th$5JS3B!#mw$!tI$O1Q1C!tY,SQ36Q3;f0O5i241z!x0$4f!yz-ffO6!sV,R!sV%!zA-5Q!t-%!tG%R!t-2TQ3=Q!tq1f0O2O5!t7+!#sf'fk!t7/S!s_5!#t9,!uR&f!#XHG!tV$!sz$p+01NO<Q1D!tp/2bQ3AQ2P!sI$!uH$!sF1!ws&2MO2S3C!sR$!t`&!sQ42hQ39Q2N!sq;2i!v[$k!sF+g0173S3D!sH,!uc'1GQ13O1!xe$8!|N'g018<S3!#rq%!sl'2O7O!#Dy,!t>+U!uQ0T!t^4UQ!uE@U!uE0!se7!uE/!sF%!u@+U!u@BQ!u;/T!u;/!#6+@Y!#6+%W!#6+AU!#6+%F!#6+FW!#6+DF!#6+<V!#6+>[!#6+G!vr+W!wy0V!w:4X!wyAX!wy0W!sF7!wy-W!wy1X!wyOW!wy1!t2-Y!tqAY!tq0X!sF7!tq-X!tq1Y!tqOX!tq,!yjA]!yj&[!yjBY!yj&G!yjG[!yjEG!yj=Z!yj?_!yjQ[!wWA\!wW0[!sF7!wW-[!wW1\!wWO[!wW/!t0-]!tP0\!tP4]!tP0\!tP1]!tPO\!tP'!y#Aa!y#&_!y#B!$$7%3H!y#G!$$:D3H!y#=^!y#?c!y#Q_!w60^!w64`!w60_!w61`!w6O_!w6,!t--a!t-0`!t-1a!t-O`!t-%!x<Ae!x<&c!x<B!$$g%3I!x<G!$$jD3I!x<=b!x<?g!x<Qc!vl0b!vl1d!vlOc!vl%p,2HT!vW$!sh$p+01_p+0!sw%Bp!~#$6!x?$!t4'ep,2LTQ2jQ39!#FS&!$ie-8O1S3!$mB'S3KO1S3!tJ&p,3lfcO2S3MO7!s|1Q1W!t#%1ZO2S3N!t/&!s`/dlO2S3O!s`3p,2D!t^2\O1S3PO1S3Q!se+d!tG%RO7!tD4D!tD'S!tD'!s]-!tD%T!#;E/!sf'f!v&/3LQ!uM4fQ!u@0!u23f!u2/3QQ!tl1fQ!t_0T!#:}Fj!{f&h!{fB!$$d%3U!{fG!$$gD3U!{f=g!{f?!$$mH!v1+h!w7Ci!w7Ai!w7@i!w7:!sg-j!t-Aj!t-@j!t-6!x=An!x=&l!x=B!$';%3V!x=G!$'>D3V!x==k!x=>20!x=Ql!vlAm!vl@m!vl8!se-n!se@n!se4!wQ@22!wQ%20!wQB!$+~%3W!wQF!ss&!wQ@W!wQ=o!wQ?4!wQP20!vK?21!vK4p,3Hsp!tf$T!#6u&JO1S3XO1S3Yp,2spO2S3ZQ1T!s3$!$9k$3[!$;n%T!sa'U!~1$O2S3\!$;S&2L!sy+2Q3!%#O%S3]O2!sk&^!sk%D!sk0D!sk$_!sk+D!sk/P!sk'`!sk+aO2g019TS3bQ2!s]+!$:A8!$9D$e!#:t&!#:|+cO2S3dg019oS3eg01;:S3f!xa$!sz$g01<KS3gQ3fO1p,1SO2Q1TQ3cQ1UO2S3hO2O2S3i!tP&!sq$=VS3jQ!sl/Q1WQ!s9&!tl&!w,%kO1O2S3l!t#&!st%g01>dS3mQ3f!x+&5!uM$3cg01@:S3n!}}$fZg01AQS3oQ1ZQ2WO!$m'$U!#;Q%p!vv%!s?/2XO!$n1/!sH&!sV%qg01B9S3rg01BUS3s!s|%f1O3pB0000i252Ha!z9$5Q3qQ3r!t0'!s}/!sC$o!$A2&:O1S3tO2Q!t]+!s4$!tv&YQ1Z!s7$S3u!th2!t-%!tS%3t!tS,!tM6!sb0!tM-^!tE/!s4$!tE&_!t:>1^!t:@!sb0125Q1fi266__sat1pB2126i27!s6%2!s6$7i28!s6%3!s6$8i29!s6%4!s6$9i2:!s6%5!s6$:i2;!s6%6!s6$;S3vQ3rp-0Q1Cg01C9S3wg01CYS3xO1g01DES3yQ!s3'eS3zQ1Cf!yn${g01ECS3|Q1C!sE$EaS3}g01FES3~!s;'G0S40g01GOS41Q4!s9$oS42g01HOS43Q!sQ&Q40Q!sG$Q!sB$I3S44!sB;WS45!u#%JBS46Q1C!|>%47g01JeS48g01KLS49!sA$3O2S4:O4g01KoS4;O7S4<g01LOS4=!t27f3O6S4>O7S4?Q2wQ41O1Q4<O8g01M!u$-2O2S4@g01MUf0f2g01NGS4AQ1wg01NaS4BO2S4CQ1!%&0$1OAf0f2O2Q4BO!~&$Om!u2%f1O3O4S4Di2<4__ff!wd$<i2=8__varmap!s8$=i2>5__wit!s5$>i2?4__x1!yc$?i2@4__p!s4%@S4E!xF%!#5\'f0O2S4F!x+$4G!s:&!s3$H!z5-?!s+$@S4If!}z$3d!#5h$4Jp,1Sf}O3i2A7__arith!tU$Ai2B;liafast_de!ty%BQ!yq-Q3w!yZ$Q!yb&Q3{Q!yN&Q3}!wI7Q!y09Q4>Q!y-9Q!y%'PLS4KQ1CQ4:Q!y2%3cO2S4LO3S4MQ!y2$PoS4N!sJ$!yS%ZO2S4OQ10Q2VO1O3S4PO4Q4;O7O7S4Q!xr,!tI>Q!t'$Q!s~&OQ1<O3S4R!sn'8Q4@Q4D!xG%!x;%!x2%!x&%!wz%!ww+f1!#7~$f0!u4$Q!$O<%4!$Ox%f1!s=%!$On+;O!x7$T!#3H/!x9&f0Q2S!x''!wx%!wi%O:O3Q3iQ!#;%'2\Q3e!#9R0!#:;%!#[y+2Q1T!#P@%!}'%U!ti%V!sj-!#:>13l!se/!sW%Q!#9y-6!sF+!#QB&np+01lfW!y\%Q4EQ!zN$2!#[&+fz!uC1!z-0!z15g01QRS4W!sA$zQ1Cf!u+$Xf1g01R0S4Y!xF$O4!zW[!#3P84O6!yLB!zj+!#4[$!%>&%2O3S4Z!yg$!zI,!zFJ!s]%!z8Ki2C4__x!#C}$C!zF1!zI$2!zI'f1!#AT&4[O!s<'1!#5#$!z77C!z=,[!xF&!x'-4!zH44Vg01RN!y,,7!xv&m!#Wn,27g01Se!#@|+!#Wo,!#Bz,;O1S4\O1S4]O1S4^!#T`$g01U9O2O7g01V]!t7,8!t7&n!t7/8g01X2!t7?!t&%_O1S4`!t/+YD!t/&Zf!t/,9!t/&o!t//9g01\=!|m&jQ3;!s}$1!%Au&4a!sz+]Q!sz&_5!sz,:!sz%20!sz/:g01`L!sz/!sm-a`!sm&cD!sm,;!sm&!#[s-2;g01d[!sm/!#XC&g01eo!sm&gS!sm,<!sm&2!sm/<g01hh!sm:j:!#`?$!#L&&!#K_$?!%Dx,oO1S4b!%@W$4cO2Q1hp,1S!#La0!s]51Q1H!v`%d!sb&e!sb$Q3=O1S4f!sd@2dO1S4g!s_&h!tC&2LT!tDCIO1S4!%Fp%4j!s^'D!s^D!zc$k!s^&l!tw%2MO1S4m!s_A4O1S4n!s_&o!s_%1!%J<1!s%42V!#Kl2!vH%pO1S4qO1S4r!tDAHO1S4s!tD&t!tD,!%F#-!$&J1!$`P17!t@%u!s,%v!t^7O1S4wO1S4x!t[=2M!tS&y!tS$g01k\S4zQ4!#O?$pO1O2O1S4{!uF@3JO1S4|!sq&}!vd/4\!tW%~O1S50!v4A[O1S51!sl%52!x3&jO1S53O3!s\9Z!sT&4!sT%4z!#Rf$3YO2S55O1S56O!$V_1O!#`oB2A!#W,%?!#W,@2!%=1$S57!#W,F?!#W,C57!#W,;2!%Ac&!#W,7C!#W,D!#]&%!va-AQ!~kBBQ!~P$!~H7BQ!~2CBQ!}tCBQ!}^$!}V7BQ!}@$!|S7BQ!|=$!{97BQ!{'$!zi7BQ!zS$!z>7BQ!z$$!yx4BQ!yj$!yU;!sk1C!vI=C!vIDC!vIDC!vI=C!vI=C!vI=C!vI=C!vI=C!vI:C!vI=!|vAE!|v&C!|vBA!|v&8!|vGC!|vE8!|v=B!|v?G!$F@H!v9-E!y/=F!y/DF!y/DF!y/=F!y/=F!y/=F!y/=F!y/=F!y/:F!y/?!si1G!v+DG!v+DG!v+=G!v+=G!v+=G!v+=G!v+=G!v+:G!v+;!|3AI!|3&G!|3BE!|3&9!|3GG!|3E9!|3=F!|3?K!|3TI!xjDJ!xjDJ!xj=J!xj=J!xj=J!xj=J!xj=J!xj:J!xj=!sg1K!u`DK!u`=K!u`=K!u`=K!u`=K!u`=K!u`:K!u`9!{JAM!{J&K!{JBI!{J&:!{JGK!{JE:!{J=J!{J?O!{JTM!xFDN!xF=N!xF=N!xF=N!xF=N!xF=N!xF:N!xF;!se1O!u<=O!u<=O!u<=O!u<=O!u<=O!u<:O!u<7!zZAQ!zZ&O!zZBM!zZ&;!zZGO!zZE;!zZ=N!zZ?S!zZTQ!wz=R!wz=R!wz=R!wz=R!wz=R!wz:R!wz9!sc1S!tw=S!tw=S!tw=S!tw=S!tw:S!tw5!yqAU!yq&S!yqBQ!yq&<!yqGS!yqE<!yq=R!yq?W!yqTU!w]=V!w]=V!w]=V!w]=V!w]:V!w]7!sa1W!tZ=W!tZ=W!tZ=W!tZ:W!tZ3!y7A!$Sc%2!$ScA2!$Sc%5=!y7G!$ScD5=!y7=!$Sc>2[!y7TY!w@=Z!w@=Z!w@=Z!w@:Z!w@5!s_1[!t==[!t==[!t=:[!t=1!xUA!$RN%2!$RNA2!$RN%5>!xUG!$RND5>!xU=!$RN>2_!xUT]!v{=^!v{=^!v{:^!v{3!s]1_!sx=_!sx:_!sx/!wsA!$QB%2!$QBA2!$QB%5?!wsG!$QBD5?!ws=!$QB>2c!wsTa!v^=b!v^:b!v^1!s[1c!s[:c!s[,!w9A!$P?%2!$P?A2!$P?%5@!w9G!$P?D5@!w9=!$P?>2g!w9Te!vA:f!vA,p,3Hsn!t\$!$4V$!uY,S5A!%~k$!s;,!v$$Q1_O2S5BO2g01l9!vD&d!vD&C!si/g01l[S5DQ1VQ!s@1!t=$!s}+5CO2Q1x!sJ2O3!wK,e!tI&!sh/wQ!t$%!sH%!$LF%5E!t5>E!}=Cm!y&&k!y&8f!xe<k!xeD!ts%i!ts$!xo=j!xo?o!xoF1!v/,g!v/&F!wX2m?S5Gg01m`S5Hg01nnS5I!#xc%jg020:S5Jp+02lg021DS5KQ1Cg021aS5LQ!%/3%!s0$!$Vt+!s5&P!uZ$!s6,!$r$&!s6&!uZ%!sF+!$Cu$!s1'D!s1&Q1U!s/2p+02h!s:'z!sy2!sS'55!se;Q1UQ3w!$+p$3!s$,S5M!s5/!s$'g022AS5N!s0$3NS5O!$Y,$2iO1O1g024mS5PO4S5QO3S5Rg0267g027ES5S!$wm0!s%_AO1S5TO1S5UO1S5VO1S5WO1S5XO1S5YO1S5ZO1S5[O1S5\O1S5]O1S5^O1S5_O1S5`O1S5aO1S5bO1S5cO1S5dO1S5eO1S5fO1S5gO1S5hO1S5iO1S5jO1S5kO1S5lQ35Q3;Q!uGD!sU%mO1S5nO1S5oO1S5pO1S5qO1S5rO1S5sO1S5tO1S5uO1S5vO1S5wO4S5xQ5LQ5Hg028SS5yQ25g029aS5zg02:SS5{Q5SQ!s\%|g02;aS5}Q!$l^$S5~Q!sl$60Q3wQ5HO1O3S61g02<o!{2'!$zc2!s0,p+01Hg02>?S62!ym11!$=i$!s9-f0O3!|n$4!$4_%!$;:@!$1v@:g02>]Q4:!$1x%!$1v@!t\+f0!tT%112?f!%0}-1!$0x-g02?D!uB/YQ1Zg02?dQ2cg02@AQ3;O1O2O2S63O2g02@a!sV-63!uXH!$6;Q<!$5{J!$=F$XO2!}2$ADS64!$<a,0Q1]!}x$!vW%S65!$63-!tJZ:Q!t23:!t206!$6bD!u'$DQ4F!&;`%0!#;k,6!$W?%4HQ1Vf1Q3u!#7S$!#7g'!x;0!#<z$O2!$6;/3O6O8Q1lQ3y!%Wn$68Q68!#94&?Q68O1g02Ak!{\&k!#9c$g02C1S69Q!#7q$mQ5!w,$!#7gGj!#7gAj!#7gViQ!#6n8Q5NO3Q!#6d'jO1O1Q5PO4S6:Q5lO2Q35O2O1Q3;O4g02D;S6;Q68f0!#>_$a!#:;$D]f0O1Q69Q6:Q5wO2O3O2i2D2bs!wm$DO2eQ!#;,+Q5QQ5xO4eS6<Q5GQ5HQ5RQ!#3S+f0Q1VQ69!sN$~O2S6=!s4'wO2S6>!su560O4eg02EZ!st%O2S6?O6O6g02F;S6@!tJ0L!sK$xQ6!$J<$6AeQ6Ag02GHS6B!sB$!t''kQ6:O3S6C!s[&60!sd,!#5Q,DO3S6Ef0O4Q!t9+kQ6:Q6EO4S6FeQ6Fg02H\S6G!#D;/nQ4cO2S6H!$';=nQ4eO2S6IQ4fO3S6J!sG6hO2S6K!#p~-S6L!sN6jO2S6M!#i&-S6N!sN6lO2S6OQ4mO3S6P!sG6oO2S6QQ4rO3S6R!sG6tO2S6SQ4xO3S6T!sG6yO2S6UQ!$5<+!$501!s%~!s%E4pO1!s$;S6V!sC=!s$QS6W!wJ%X!v?6}O2S6YQ50O3S6Z!sG552O2S6[Q53O3S6\!sG64O2S6]Q56O3S6^!sG51gO2S6_Q1hp!~\&3S6`!sN6!yM$a!#GP+!$h[%S6bQ3rO2S6!{'$dO2S6!zi$fO2S6!t'$!zW$iO2S6!sj$kO2S6!ys$mO2f\Q6GQ6JQ6mfX!s1$LQ6lfT!s1$NQ6kfP!s1$PQ6jfL!s1$RQ6ifH!s1$TQ6hfD!s1$XQ6gf@!s1$ZQ6ff<!s1$\Q6ef8!s1$^Q6df7!s1$`Q6cp+02Z!s4$bQ3rp!#Y}$fO4!s$;!v0,!}_$Q!#8$'n!#8$Nk!#8$Ak!#8$Vj!#8$H!ww$!#8$%nQ5l!#Lu26I!uN&6nQ5{Q5lQ5}Q3<O1O2S6o!sT4K!sT-SQ5qO1S6p!sL4M!sL1rO1S6q!sL4O!sL-}!$C#$6r!sL4Q!sL04!t@$s!sL4S!sL1wO1S6t!sL4U!sL06WO1S6u!sL4Y!sr1~O1S6v!sL4[!u41jO1S6w!sL4]!v$0!#I5%vO1S6xO1S6yO1S6z!s\4_!s\-|!sD4a!v|1pO1S6{!sL&3r!#QR&!s$5S6|eQ6|eg02I7Q6n!{-&Lg02JES6}!#=i$JeS6~O2S70g02L3S71Q1CQ6~Q4bQ5lO4Q5LQ70Q!s=,dQ6o!s=6gQ6p!s=6iQ6q!s=6kQ6r!s=6nQ6s!s=6sQ6t!s=52MQ6u!sT6|Q6v!s=551Q6w!s=51ZQ6z!s=6eQ5|!s=6iQ6{O4Q3wQ70O1!}F7!s$%S72O3S73eS74Q73Q6GQ1DQ2SQ1V!$oi7!s%~!s%]4_!#:a/75O1S76O1!s$?S77O1S78!sLA!s$CS79O1S7:O2S7;!#bs%DQ2[Q1V!#6q+!sE%<O2S7=!sH&!$oW%Pp+02lO1O2S7>!sZ$!s8'!s[&?O2S7@!s[1!%L>+S7A!s[$!#7c'1GQ78O1S7BO2S7CO2S7D!sc0!#7~$!t@&EQ1V!s8,Q4|O2S7FO2S7G!s[&3\!xv$2LT!t^&HO2S7I!sD'_!sD%D!sD'JO2S7K!t?1UO2S7L!$pA%4^O2S7MO2S7!#Cj$DQ!sB+1GQ!x#%OO2S7PO2S7Q!sq/!#9'$2S7RQ1V!s3$!$Ra&2Q!#A6&S7SO2S7TO2S7U!sc&!#c=%z!vB/!xi$VO2S7WO2S7X!tZ33QO2S7YO2S7Z!uE055O2S7!xM$55!ul&\O2S7]!uE612Q79!te%!un$_O2S7`!sO34`O2S7aO2S7b!v276O1S7cO2S7dO2S7e!t^/g02LSS7fQ1CQ38Q5NQ1UO4S7gO2S7hQ1VQ7gQ!tK%iO2S7j!uC0!s^&!$]~%!sc+!w'$l!sc$k!sc&mO2S7n!sc79!s^,oO2S7p!s^$o!s^&qO2S7r!s^7:!s^,sO2S7t!s^$s!s^&uO2S7v!s^7;!s^,wO2S7x!s^$w!s^&yO2S7z!s^7>!s^,{O2S7|!s^${!s^&}O2S7~!#Dh$80O2S81O2S82O2S83O2S84O2S85O2S86O2S87O2S88O2S89O2S8:O2S8;O2S8<O2S8=O2S8>O2S8?O2S8@O2S8AO2S8BO2S8CO2Q6GQ2SQ7;!$ii1!$q-$p+026!$ig=!#Z%U!$o=J!#XN$6Q1C!{B%8D!#XI&8E!$o=O4S!#X0$!sl%F!$ng=!ud6O4Q6GQ7=Q8C!vH$[Q7<!$m3<p+022!vM:!$iS,CQ5LQ3xg02LoS8Gg02M[S8H!#?B$NDS8I!zV%O2Q!s<$Q!s7&!|+%O2!s6'!xd$JO!#gA$NmS8KO2!wY'O3!w[+!$n<$!s+&!$n-$f3Q4XO4f1!s=5!s62!$ns$!z7$L!#If%!$nho5!$nhRHO2S8MO3!$nc:!tdh6O6S8N!tgH!td%\O2S8OQ4L!tgU!t2@7Q64Q8M!#ei&!sr'8EO8S8PO8!{pHCi2E4__x!#gR$E!|+%i2F4__p!#qV$F!z_31Df3Q!$p~$Df5!$q'%3!$zr$8Q!$xg%!#8h$f3!s0$f3!|p$!|m+!s+/!$qQ0E!},%!s+$F!}3$Q2[!}6$!$qd0!|\$!}J$p,4HPBLO8!}Q6@Q8B!s/$>Q7?!}Q21T!#@T%n!%l-'2!s8-+02:O!$wt?!}d-Q8G!}D05TO2S8R!}X1>!}i39O2Q8JO3S8SO3O3Q8KO2S8T!sy'!s/>!t<13A!t$3@O2S8U!s:1?O2Q8SO3S8V!t<+!sv4!u%+!sc2;!sc&!tv-W!sc'W!sl7V!t0'!#3y'!s$1!#4/?4!s622Q!#3f$!#4A3!sO34!#4A%4O2!#4>Gg02OYS8X!}3V!~?$8OQ8MO3S8Y!~7$!#lx$!$n8@2Q!$mv;8ZO2S8[!~-'!teX!tQ/!%=`,!s%,!s;-!$oV$!t[;\O2S8]Q48Q8O!#rT'!tJ?8!%,C$7!#54'!#56D!w@]!#6Y%dO2S8^Q4LO3S8_!t{$!v^`!ug&^!ugH4L!ug~!ug,!uN&!wKJY!u70!#;B\!#9pA!t`S!#<|e!t`F!w~I!vo%!t`e!#>CC:!tc$M!t65!#=4$!s$'!#=<F!#=4$i2G4__x4!s4$G!#FH/!s%+!%Gf&f3f1O2Q8Z!%4b'8\!#C2$`Q1Tf1Q1U!#]m$!sD'Q!sR+8`!%H$%!ss,4Q3cO2f5!$3b%Wf5f3O2f4!#>%$DQ28!s>&6f4!%8''!s?1!%8E-Q1Df9Q1Tf5f6!#>l,7!#>l$7!#>l<!s+;!#?+6G!#I9'1!#Wm,nO1O2!%7C,!#?A+!sE'fhfi!%SU$!#?K++02:!#?P&<!#?P5DQ8A!s/$AQ7C!#?P2!#XI-3uO2!s5,p,4HLBr!#M\p!%?M;66!%6oK!#Mx-BO2!{%'!%>1TVf0!#~~%!#N$%BO!%=f87A!v5B!w0&GQ8@!s/$EQ7F!#CZ4!#[n$nO!&m~$!s5,p+02?!w-~!w-/!~tF!vy%2M!vy,!w`V4|!w`_Tf0!&qB'Vf!#_>$!w`81!#_y,!|L%!vt?!wm&IQ8?Q6GQ3\Q7H!wm23^p,2LT!%Xe$!wZ~!wZM!%H+1]O2!#Nj<!#VaQ!%Fx0]!#5Y+!#Vm93\!v;<!vy&KQ8>!vy$_Q7J!vy3ap,2D!sd$D!vy~!vy]`!vy|`!vyE_!v;<!vy&NQ8=!s/$LQ7Mg02P=S8!$;]$Tg02Pk!s1+Q`O3S8b!#`9$8cQ4Ag02REg02RkO2S8d!sw&QQ8<!sw'PQ8cQ!s@+UQ8;!s/$RQ7T!#9$4!$FK$m!$6T+!s5$p+02_!#8|~!#8|-5O7S8e!#9#US!#4E]67O2S8f!#8{%S!#4A>!v0$!v7=!w-&XQ8:Q6GQ5AQ7!%N:25B!$9}3!vzo!v[XV!v[Y!vQ+V!vQ:5A!ubA!vM&ZQ89!zo'Y!zo0]Q88!s/$[Q7\!z4z!vD@!#3G$YO2S8gQ48!$D|->!#<,K7Q48g02SQ!w?&8gO3S8h!znYQ1TQ3Yf0O2f!$S|&UQ4zf1!tu&i!wR:3[p,2sp!%mi$!#?{~!#?{Q!%TFR8hQ64Q!#kD'!#?kZ!#ag'8i!#Ip0!vR0Z!vR<!z_&`Q87!zy'_!zy0bQ86!s@'a!s@0eQ85!s@'d!s@0jQ8!s/%hQ7iQ!#8T&Q8bQ7gO4!sN,nQ83!s/$lQ7m!sN1k!sN/rQ82!s/$pQ7q!sN1o!sN/vQ81!s/$tQ7u!sN1s!sN/zQ80!s/$xQ7y!sN1w!sN/~Q3r!s/$|Q7}!sN1{!sN'!$7%>!s$5!#x$1T4S8j!$7=%o!$7=Nl!$7=Al!$7=Vk!$7=HlO1!$7=&8kQ5kO2S8l!zC&l!zC$O2!#wF/8jQ8kQ5mO2S8m!sO&m!sO>nO2S8n!sO&n!sO>oO2S8o!sO&o!#N+$!sO8pO2S8p!sO&p!#Is$!sO8qO2S8q!sO&q!tI>rO2S8r!sO&r!sO>sO2S8s!sO&sQ4^!sO;tO2S8!%t`%8tQ7O!sO;uO2S8u!sO&u!#>q$!sO8vO2S8v!sO&v!#;e$!sO76xO2S8w!sO&wQ3Q!sO;yO2S8x!sO&x!ul=37Q6yO1S8!sW$z!sW&zQ7^!sW=8!sW${O2S8|!sW&|Q4`!sW>{O1S8}O2S8~!sW&~Q7c!sW>}O1S90O2S91!sW%91!ta@90O1S92O2S9!#qC$Q93!sWA2O1S94O2S95!sW&5!sWA4O1S96O2S9!#Z_$Q97!sWA6O1S98O2S99!sW&9!sWA8O1S9:O2S9;!sW&;!sW'!$<`>!s$5S9<eQ9<eg02U>!yw$LQ6}g02VMS9=Q1CO2S9>Q71Q!s4$Q5kQ7:O4S9?Q5LQ!s@0m!s@&@!s@4n!s@&A!s@4!~>$4S9B!s@4!~/$4S9C!s@4q!st&D!s@4r!s@&E!s@4!}Z$4S9F!s@4!}K$4S9G!s@4!}<$4S9H!s@4!},$4S9I!s@36xQ3QO4S9J!s@4y!tj&K!s@38yQ7!tj$L!s@4{Q4`O4S9M!s@4}Q7cO4S9N!s@390!st&O!s@42!s@&P!s@44!s@&Q!s@46!s@&R!s@48!s@&S!s@4:!s@&TQ3wQ9>O1S9U!#9x6!s$;S9VO2S9WeS9XQ9WQ6GQ!#E3'1U!#:Q+nO1Q38f0O3S9Y!{l&Y!#72%S9ZpB!&jl$D!sd>!$+S$!si%[!si&[!#3u%S9\!si%S9]!slA9!sg%!&+P%9^!sg+_!sg'`!sgA:!sg%a!sg&a!sg+b!sg'c!sgA;!sg%d!sg&d!sg+e!sg'f!sgA>!sg%g!sg&gQ4a!sg%h!sg'i!sgA?!sg%j!sg&j!#9f%S9k!sg'l!sgA@!sg%!#?1%9mQ4s!sg%n!sg'o!sgAA!sg%!#>O%9pQ!%jG+;!#wj%9q!sy%r!sy's!sy@5T!sy%!#=V%9tQ1e!sg%u!sg'v!sgAU!sg%!#<t%9w!$@H+!s%53k!#yl59x!t?%y!t?'z!$:K$9{O2S9|O2S9}O2S9~O2S:0O2S:1O2S:2O2S:3O2S:4O2!$5A$Vl!tg,f0O2Q9ZepB0123Q6GQ9]Q:4!sO%XJS:5!&M~$!sN%\!sN/`Q:3Q1CQ!sI%dl!sI%_!sI/cQ:2!sI+d!sl'b!sI/fQ:1!sI,!sl'e!sI/iQ:0!t_%Yhf0O1Q9h!sE/lQ9~!sE%[L!sE%k!sE/oQ9!$PM%\n!sE%n!sE/sQ9|!sE%^R!sE%r!sE/vQ9{!sE%`6!sE%u!sE/z!$p&$g02aZ!sE%y!sE'!#JW:!y=2g02c<S:6!#JD$31!#JDNn!#JDAn!#JDVm!#JDHn!#JD+:7!#6{&:8!{E%:8!#6{%!#6x8:6Q:7!#6q/:!#@{%:9!#4^%!s_@!#6d$:!+1`%::!sZG!#6W$:!#AZ%:;!sZG!#6J$:<!sZ&<!sZG!#6=$:!+/>%:=!#6=%!sZ@!#60$:>!sZ&>!#60%!sZ@!#5{$:?!sZ&?!#5{%!sZ@!#5n$:@!sZ&@Q!#5\$!sZ?!#5O%:A!sZ&A!#5O%!sZ@!#5B$:B!sZ&BQ!#4j$!sZ&!#El:S:CeQ:Ceg02dG!{u&0!{uOm!{uBm!{uWl!{uIm!{u+Q!#A;13!{r$!s=5!$N2%7c!sB69!s=9:!s=9;!s=9>Q4a!s=6?Q3Q!s=6@Q4s!s=6AQ9q!s=55TQ1e!s=6UQ9xO4Q!#Ck;2S:DeS:EQ:DQ6Gg02eV!$tG%oQ:7Q71g02fdS:FQ1wg02h0Q!%,P$!$\q21Q33!#;c/:GO3S:HQ25O4S:IO4S:J!#Z{%!zX%36O!$&}%!y\$:GO!&45$!#b2b?!#e2M!#rO35O2!%#@'!$MrP!uM'!&=s$5O2!#aP9!$P]+8!#dzp!$P]J!uh1:G!#u9'!&@yW!&@`,!x0+!un8!$Pg+8!#d>3!#4\'1WQ69Q:7Q5lO2S:K!vg&!t1%Q:K!t2,O2eg02i<S:LQ:7Q:HO2eQ1wp-0g02jGQ!zo$Q:IO3g02jd!{:-g02kn!sF-S:MO4Q!sm&MO2!%>7,101eQ:JeQ1fO4g02lK!|&/5LQ6}!so%O2S:NQ:IQ3wQ:NO1O3S:OO4S:PeS:QQ:Pg02mZS:Rp,2fxQ1Fg02nlS:SQ5_Q5LQ1wQ25Q3wQ1w!sc%!#5W$?Q6~O1Q6;Q6~Q5w!$E7$!s<&!sN%UQ72Q9VQ:Op+032Q!#7<Go!#7<Ao!#7<Vn!#7<9S:VQ5N!#7=+o!~|%WQ5PQ1t!%Bi$30Q1vg030KS:XQ5}Q1{O1S:Y!w%$~Q5S!$^K%!s4+!$UV%!s9'6z!sB-:!sP0;!sK,s!s/'t!s/'w!sO-A!s]/5T!s4,l!sT'p!s/'q!s/'o!sJ'~!s8'r!s/'u!s/'v!s|-]!t20^!s40_!s40`!s40a!s40b!s40c!s40d!s40e!s40f!v%,{!s='!ux-5i!sT0jO1Q3w!z%%3!s$aS:ZQ3wg031ZS:[O1Q90Q!#:F$!#]?'!#]-'!#\u'!#\d'!#\S'!#\B'!#\1'!#[x'!#[g'!#[V'!#[E'!#[4'!#Z{'!#Zj'!#ZY'!#ZH'!#Z7'!#Y~'!#Ym'!#Y\'!#YK'9T!s/&!#??-7!#??>^!#??8^!#??8^!#??8!s=7>!s=9?!s=9@!s=9A!s=85T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9i!s=9j!s=%!#aWP!s$cS:\Q5LQ:FQ:HQ3wQ:F!#;0$]Q3w!#<^%:FO2O1S:^!sF'Q5LQ6}!s%'~!#j7$:_Q9=O2S:`Q6~O2S:aQ71Q!s4$!s/$_Q9=Q71!sV%!#FT$O4Q3;O4Q5w!$}<$:a!tJ%bO9S:cQ6EQ4AQ6}g032fS:dQ3y!%=1$2S:e!sz$!s9+Q!sU$O4S:fO2Q1aQ:eg0345S:gQ1FQ!#>7$4BQ:TQ:Ug035<Q1t!#=b$g036NQ1CQ:VO2Q:OO5S:hQ!%>D&8Q:fO3dQ4Cg036nS:iQ1!#XU$16f1!%W9+6f2O1f1f0!%Av+37LS:jf3f2O2Q!s/$!&WM$:k!#C7$!sN%Q:j!+fP$!s/%!%B`+6f3O1!+sX$!sV%S:lQ:k!sB&4O1!t$$!sB&g0386f2!tO%f0n20!#B4&12!s-%0i2H2b!$eK$Hi2I2b!&c~$Ii2J1n!s1$JS:mQ!uW4:lpB112H!s+$I!s+$JS:nf0Q1<Q1uQ1hQ1tO1S:oQ4AQ1CQ1t!wI%!uR$!sK%!uT$Q1<Q:oO2O3dO4i2K1HpB212KS:pf4!+v;$f0OL!%\;-g038ZS:q!#Rj%3!#RjM30!s6,!#BT6!sF,!#BTNo!#RjG30!#[a,rg039eS:sQ:cO1S:t!y:%DQ!+li&Q!+ld$3:oS:ug03<=Q72g03=KO2S:vQ:tO2O2Q25O3S:w!%3-%!%]W&35!yl'x!#I},0!vZ%>TS:y!#Gi$31Q:rQ:cO4!%`/333!#DD%1Q1vO5S:z!%`2-hQ69Q!u;$?^S:{!u;&|O2O1g03@fS:}Q:r!se$g03B3S:~!sJ%;!u]$vO5!%q}&!yz$1O!%ad0!xJ+4!xJO1!xJB1!xJV30!xJI1!xJ,;1Q!x=0!wd56!wd&;2!wd2Q!w_+2Q;1!w_:4!w_&2!w_%;3!w_4;1Q!wR%Q:}Q;1!sv&!w@9!%e|?35!t:&!s`%S;4!t:/|!s@,!%:K%!%ef<31!%ef@32!#Mc$!%ef737!%ef:S;5O!%kZ/!yU16!yUO3!yUB3!yUW2!yUI3!yU-6!yUC8!yU'7!yU<4Q;6!yU:6!xA&4!xA&8!yU56!yU/6!sv&!yU3!w/07!w/O4!w/B4!w/W3!w/I4!w/-9Q:tf1!w/51b!$cO%!w5%9!w5':!w5<5Q;9!w5:7!w5&5!w5&;!w5+1!w5'9!w5/9!sv&!w51!}\A9!t2&7!t2&<!}\47!}\J5!}\B6!}\?;!}\==!}\0!yM+9!yMO6!yMB6!yMW5!yMI6!yM->Q:tf3!yM86!yM-<!yM'?!yM<8!u}&:!u}O7!u}B7!u}W6!u}I7!u}-@!{W::!zK&8!zK&A!zK+4!{W'@!{W/@!sS%!{W4!v{47!v{-!,-`%S;B!v{<!%Te%3;!v{O8!v{B8!v{W7!v{I8!v{-C!v{:;!v{&!,3F$S;D!v{+5!v{'C!v{/!tN$9!v{1!#3R@=!t0&;!t0&E!#3R3;!#3RI9!#3RA:!#3R>?f1O2S;F!#3U8G!#3U/!y>29!y>$;FO3S;H!y5<<!y5&>!y5O;!y5B;!y5W:!y5I;!y5-I!y5:>!x'&<!x'&J!x'+8!y5'I!y5/I!sS%!y52!vD-=!vD&?!vDO<!vDB<!vDW;!vDI<!vD-K!vD:?!vD&!,6a$S;L!vD+9!vD'K!vD/K!sS%!vD-!|QA!&sE%3!&rP$S;M!|Q4?!|QJ=!|QB!&rt>3!&rt;S;N!#<}0!x\'?!x\&A!x\O>!x\B>!x\W=!x\I>!x\-O!x\:B!wT&@!wT&P!wT+<!x\&!uk%B!ukO?!ukB?!ukW>!ukI?!uk-Q!zf/Q!u]%!zf0!v+3C!v+&!,:m$S;R!v++=!ym${O1S;S!sH,O3S;Tf0!$6z&!su$!s[3!va+C!vaO@!vaB@!vaW?!vaI@!va-UQ:Y!va+U!up%3wQ:[O1O3S;V!vi<!+Ao%3!+@z$S;W!v4+>Q!va%!+A<&!}9%e!~F$;TQ:mQ!#^h'|Q;S!#^`&{!#^`2|!#^`';S!#^`%!#^[$!#;3&!,Kj${Q1fg03C<S;X!s7%O2dO3Q;SO3Q62Q1=Q;S!sV$!u93F!u9&D!u9&Y!u9+@f0!s?,O3i2L1b!xs$LS;Zf1Q1|f0O6!sx5!&wy%3!&w+$S;[!sx+?!#5R%!&wF&g03C_S;\!#6G=G!ss&E!ss&]!#6G3E!#6GI!&-l%1S;^!#6J:DO1O1S;_!#6M:I!#6M<`!#6M&!%tF$!|4&!vk-!t|&D!t|1@!t|0:!t|,B!t|+aO3S;b!sL,!,GF$jO2S;c!u1,C!#8U$S;d!u101bfB!#GZ,H!u75S;eO2S;fO2S;gO2S;hf0!u8$!tk%;gQ!&$Q,f@!&$N$;i!&$N9f@!&$K$;j!&$K$;k!sD3hO2S;l!&$H/;m!sK3!uT$n!&$E/;o!sK3lO2S;p!&$B$;q!sD3oO2S;r!&$?$;s!sD3tO2S;t!&$<$;u!sD3yO2S;vQ4{O3S;w!sD3}O2S;x!%}>$;y!sD25!x|$z!%};$;{!sA04O2S;|!%}5$;!sl$~O2S<0O2S<1O2S<2O2S<3O2S<4O2S<5O2S<6O2!}w&!x1%F!'1&%=!t%%f0!wP-!}T%ftQ;if8Q4cQ4A!#gm$Q4cQ5LQ22Q1g!s/'cQ15Q4aQ1fO3Q3wQ22O1O3O3S<!+4$&6Q6GQ;kQ<6!tP3e!tP14f!tJ+pQ;jf8Q4e!tJ-eQ!sy2mQ<5!sy3h!uK5!y6&!t$&lQ;lf8Q4h!t$-h!t$3oQ<4!t$3j!t$6D!t$/hQ;nf8Q4j!t$-j!t$3qQ<3!t$3l!u}2m!sy+dQ;pf8Q4l!sy-l!sy3sQ<!xJ4o!sy2r!sy+`Q;rf8Q4o!sy-o!sy3uQ<1!sy3t!sy2x!sy+\Q;tf8Q4t!sy-t!sy3wQ<0!sy3y!sy2{!sy+XQ;vf8Q4y!sy-y!sy3yQ;~!sy3}!sy15!&CN&LfTQ;xf8Q4}!sy-}!sy3{Q;}!sy252!sy23!sy+PQ;zf8Q52!sy,52!sy0!sp14!sp26!sp+OQ;|f8Q54!sp-4!sp-!$Q]8`f@O1e!u/$bQ;fg03D9Q!#8P'!#B''F!#B'NC!#B'AC!#B'VB!#B'HC!#B''g03DWQ:ZQ1g!uw$1Q;a!,_C$1!v@$=Q;a!w$$;b!#?~&^!vy/!#;G'D!#Lf'!w0%!sd'^!#AX%!s_$;^O3eQ!,[\$gO2f0O6i2M1!$?w$M!v~$dQ;e!x=21!~p2;_!t3'p+031Q;cf8Q1!~l-1!~l022Q26f:f1g03Eaf1Q<7Q24Q4Cf0O5O2i2N2Hr!sv$N!s+$0!xd%S<8O4O4i2O3Hms!tp$O!#CQ$i2P4__rc!s4$P!sZ$Oi2Q4Hinv!s4$Qf1f0O2n211100001012!#}\%!sF$Ki2R3Hf!tC%R!sSES2H!,f:$S!sRC!s+$1!sL'0!sL-123000i2T1e!u-$Ti2U4Hsok!s4$Ui2V3Hfb!s3$Vi2W3Hv!s3%Wi2X5Hpin!uy%Xi2Y4Hsc0!s4$Yi2Z3Hs!v$%Zi2[2CL!tQ$[!#C^$!&[f/FO2!&D<+!&QW&Q5yQ4BQ5zQ!&Q'&<9!$':'3S<:Q!&Dr-!sB,!%7D$6>Q6=!&D\4<9O4eQ!&DO$Q!&DJ9<:O3O4S<;eQ<;Q!&DE$!&D5'<9Q6DO3S<<!&Cz5<<O4S<=eQ<=Q!&+U$!$kX$!$O2$:QQ:PQ!$EG+Q!$EB-4B!$EB,<>Q!$Du3!$C:$!$C'5Q!$B~%}O1S<?Q:Z!#L_&Q90Q:\Q:]Q!$1M,:bO9S<@Q<<Q4AQ!$023!s@$O4S<A!}S%:eQ!$0,1!tj%!$/e/<A!$/e$Q!$'l<Q:qQ:rQ:sQ<@O1S<B!$%X7Q:uQ:vQ<!%$Q$25O3S<CQ!$%,3Q!$%$0<@!#V$'!$$f7Q:{!tD&D!#P%&!$$\%Q:~!s@&EO!$$WH;1Q!u20<CQ!#~6B!tm-!#}t8!te,!#}t&!t]:!#]?5!#}Z0~p!#}Z-!#|<:;6!u:5!#ysA!u:/!#yY7!u:-!#yY%!u:4!tL'9Q<B!#wO,<CQ!#w2B!tL/!#vp7!tL-!#vp%!tL2!vX7<!vX4!#vV'!#u84;>Q<B!#s-,<CQ!#ri?;@!u+0!#pE7!u+-!#pE%!u+4!t:+!#p$>;C!t:0!#m\7!t:-!#m\%!t:0!v>7E!v>4!#mB'!#ky4<CQ!#ke?;I!tr0!#iA7!tr-!#iA%!tr2!#iA/;K!sx0!#fu7!sx-!#fu%!sx-!uj7M!uj4!#f['!#e=<;O!tX0!#bq4;Q!tX/!#`g%!tX0!s`%!#`M2}O1S<!t3$!#`M'<G!#`MD;UQ<?!#C7$!#^-1!#]l/!t$%!#]l6<G!#]l/~Q<F!#]l&}O!#]l1~!#]l'<F!#]l=}Q1fQ!#]g%}!#]g$<F!#]g'<FQ!#\v$~!#\v,!#\\0!wS$!'T|'!#\W4!#\=0!sT$!#\='!#ZqF!sX$!#Zq';hf0Q!#Cl$!#Ce-!#C]-!s+$Q!#BTGR!sLH!#CHc!#CC$!#C;$!#C4$!#C,$!#B|$!#Bt$!#Bm$!sp$[f0O1n200212L!sq%2!sz$!s'$i2\2b!sy%\!s+$Li2]4Hsn'!s4$]i2^2P!vt%^i2_2P7!s2$_!tm+0!u;9i2`3P1!sS%`!#F^Da3P16!s3$a!sSEb2P!sR%b!sREc2P!+i\$c!sREd3P1!sS%d!wD7!sS1e3P1!v6%e!sSEf3P1!$H2$f!sSEg3P1!#LL$g!u&Eh3P1!s3%h!t$=i2i3Tbd!x@$ii2j3Tx!s3%ji2k3Tbl!s3$ki2l3Tx!s3%li2m3Td!#IN$mi2n3Tl!s3%ni2o4RODP!s4$oi2p4RODS!s4$pi2q4HDT!yS%qi2r4HL!s4&ri2s4Hsp!s4%si2t3TD!v`%ti2u3TD!v@%u!yqEv3TL!s`%v!vmEw3TL!t$%w!v@?x1a!tg$xi2y3Cp!#jV$yi2z5C594!st%z!tiE{5C593!z]%{!tkE|3C!{^&|!sSE}3C!tW&}!sS?!u;%~3Cs!#N~$~i303CsnpB213!sF%~!s2%i313_H!z&$31i322MP!s2$2!tZD332MS!sR$3!sRE43_H!wu$34!sSE53_H!wu$35!sSE63_H!s3$36!sSE72_H!sR$7!sRC!s+$Z!}3?212x!sr%i382HD!s2$8!tRE94HPB'!sT$9!sTE:3HS!sS%:!zy>3;3HL!|d$3;i3<3Hpd!sZ$<i3=3Hb!{0$3=!zyD3>3Hbv!sS$>!sS=i3?4HBI!t=%?i3@4Plen!s\$@i3A3Ps!s3%A!t>EB3PLB!sS$B!sSEC3Pdl!sS$C!sSED3Pfc!sS$D!sSEE5Pb!#ZU%3E!sUEF3P!~{%3F!wZ?G3HP!vC%Gi3H3P28!sZ$Hi3I3P14!s3$Ii3J2H!z+$3Ji3K3Hs!yk%Ki3L3HAG!s3$Li3M2H!}O%M!tnEN3HRC!sS$N!sSEO2H!wH%O!{S+!sR<P2!tl&Pi3Q1s!s1$Qi3R1m!s1$Ri3S2m!}C%Si3T4reg!sK%To").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma head_blk : forall regs m0 m s sx,
  CI m0 m s -> 0 <= sx -> LB + sx + 1 + 1 + 1 <= PBL -> sx + 3 < 2 ^ 31 ->
  KREGS regs -> getr regs 14 = zw sx ->
  let dist := sym_dist s sx in
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_compress_block + 0x6c)) : word) m s6p_rom)
           (mkst R (if dist =? 0 then ((waddr! (AddrP.f_compress_block + 0x144)) : word) else ((waddr! (AddrP.f_compress_block + 0xb4)) : word)) m s6p_rom)
    /\ KREGS R /\ getr R 14 = zw sx
    /\ getr R 31 = zw (sym_lc s sx) /\ getr R 28 = zw dist
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using HDT HLBr HLT HLb HPBL HT Hsn Hsp.
  intros regs m0 m s sx (HB & HRC & HP & HAG) Hsx Hroom Hsx3 HK P14. cbv zeta.
  open_br HB HRC HP.
  destruct HK as (P10 & P13 & P11 & P12 & P15 & P5 & P6 & P16 & P17 & P7 & P2).
  rewrite sym_dist_eq, PLB. rewrite sym_lc_eq by (first [exact Ppb | rewrite ?Plen, ?PLB; lia]). rewrite PLB.
  pose proof (wb_range (ds_pending_buf s) (LB + sx)) as W0.
  pose proof (wb_range (ds_pending_buf s) (LB + sx + 1)) as W1.
  destruct (Z.eqb_spec (wb (ds_pending_buf s) (LB + sx) + wb (ds_pending_buf s) (LB + sx + 1) * 2 ^ 8) 0) as [CD|CD].
  - run 40%nat [true]
        [RVal (EAdd (EVar 33) (EVar 35)); RVal (EApp1 0 (EAdd (EVar 35) (EVar 41)));
         RVal (EApp1 0 (EAdd (EAdd (EVar 35) (EVar 41)) (ELit 1))); RVal (EApp1 0 (EAdd (EAdd (EVar 35) (EVar 41)) (ELit 2)))]
        (KP ++ [(14, EVar 41)])
        [S; PB; ds_pending s; LB; ds_bi_valid s; LT; DT; 0; 0; sx; sn; 0; SP; 0; 0; 0] (ds_pending_buf s).
    all: try (nf; rewrite lor_shl8 by (first [apply wb_range | lia]); lia).
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|].
    regs_of HR Hfr.
    let A := fresh "A" in symex_reg HR (28%bv : reg) as A; rewrite A; nf.
    rewrite lor_shl8 by (first [apply wb_range | lia]). reflexivity.
  - run 40%nat [false]
        [RVal (EAdd (EVar 33) (EVar 35)); RVal (EApp1 0 (EAdd (EVar 35) (EVar 41)));
         RVal (EApp1 0 (EAdd (EAdd (EVar 35) (EVar 41)) (ELit 1))); RVal (EApp1 0 (EAdd (EAdd (EVar 35) (EVar 41)) (ELit 2)))]
        (KP ++ [(14, EVar 41)])
        [S; PB; ds_pending s; LB; ds_bi_valid s; LT; DT; 0; 0; sx; sn; 0; SP; 0; 0; 0] (ds_pending_buf s).
    all: try (nf; rewrite lor_shl8 by (first [apply wb_range | lia]); lia).
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|].
    regs_of HR Hfr.
    let A := fresh "A" in symex_reg HR (28%bv : reg) as A; rewrite A; nf.
    rewrite lor_shl8 by (first [apply wb_range | lia]). reflexivity.
Qed.

End Walk.
End FXG.
