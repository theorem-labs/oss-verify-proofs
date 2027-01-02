(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires). *)
(* Modified by Theorem Labs, 2026-12: its redefinitions of Step.step_core and Step.zstep made Local;
   names for the bodies it gives Step.step_core and Step.zstep. *)
(* Modified by Theorem Labs, 2026-12: 2 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; lines that got too long are broken; a new comment says what the modules hold; the proofs are the
   sources' own; the sources, in the order of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Lib/StepDiet.v,
   sha256 6d0bb7b943964a658de74b960d9cc32695bc57acdc5239098cfade24ae07d777;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Lib/StepFast.v,
   sha256 26ca26c75fe8b9d94dec25d5b3ee924edd1e40ab7af652c802f36f41d9e70f78. *)
(* 2 modules, each named after the file that it was; other files name them
   MachineSteps_FastStepsAndStepDiet.<module>. What they hold:
   - steps of the machine, and the tactics that take them: StepDiet, StepFast. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List Bool.Bool micromega.Lia.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From Ltac2 Require Ltac2 Printf Constr FSet Env Bool.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec Mem FP Cells Exec MachineStepsAndNumberGoals Frame.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require ZArithSel.

Module StepDiet.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem FP.
Import Ltac2.Ltac2 Ltac2.Printf.
Unset Lia Cache.
Unset Nia Cache.
Set Default Proof Mode "Classic".

Ltac2 mutable diet_debug : bool := false.
Ltac2 mutable diet_min_size : int := 6.
Ltac2 mutable diet_types : bool := true.

Ltac2 Type exn ::= [ Diet_skip | Diet_stuck ].

Ltac2 kof (r : Std.reference) : constant :=
  match r with Std.ConstRef k => k | _ => Control.throw (Tactic_failure (Some (Message.of_string "diet: not a constant"))) end.
Ltac2 cof (r : Std.reference) : constructor :=
  match r with Std.ConstructRef k => k | _ => Control.throw (Tactic_failure (Some (Message.of_string "diet: not a constructor"))) end.

Ltac2 head_args (c : constr) : constr * constr array :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.App f a => (f, a)
  | _ => (c, Array.empty)
  end.

Ltac2 is_constructor (k : constructor) (c : constr) : bool :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.Constructor k' _ => Constructor.equal k k'
  | _ => false
  end.
Ltac2 is_constant (k : constant) (c : constr) : bool :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.Constant k' _ => Constant.equal k k'
  | _ => false
  end.

Ltac2 rec is_pos_lit (c : constr) : bool :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.Constructor _ _ => true
  | Constr.Unsafe.App f a =>
      match Constr.Unsafe.kind f with
      | Constr.Unsafe.Constructor _ _ => if Int.equal (Array.length a) 1 then is_pos_lit (Array.get a 0) else false
      | _ => false
      end
  | _ => false
  end.
Ltac2 is_z_lit (kzpos : constructor) (kzneg : constructor) (kz0 : constructor) (c : constr) : bool :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.Constructor k _ => Constructor.equal k kz0
  | Constr.Unsafe.App f a =>
      if Int.equal (Array.length a) 1 then
        (if Bool.or (is_constructor kzpos f) (is_constructor kzneg f) then is_pos_lit (Array.get a 0) else false)
      else false
  | _ => false
  end.
Ltac2 rec pos_bits (c : constr) : int :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.App _ a => Int.add 1 (pos_bits (Array.get a 0))
  | _ => 1
  end.

Ltac2 rec size_upto (cap : int) (c : constr) : int :=
  if Int.le cap 0 then 0 else
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.App f a =>
      Array.fold_left (fun n x => if Int.ge n cap then n else Int.add n (size_upto (Int.sub cap n) x)) (Int.add 1 (size_upto cap f)) a
  | Constr.Unsafe.Lambda b c1 => Int.add 1 (Int.add (size_upto cap (Constr.Binder.type b)) (size_upto cap c1))
  | Constr.Unsafe.Prod b c1 => Int.add 1 (Int.add (size_upto cap (Constr.Binder.type b)) (size_upto cap c1))
  | _ => 1
  end.

Ltac2 Type diet_ctx := {
  bad : constant FSet.t;
  zbin : constant FSet.t;
  k_ztobv : constant; k_unsigned : constant; k_sext : constant; k_zext : constant; k_lbw : constant; z_2p64 : constr; k_zadd : constant; k_zmod : constant; k_zshiftr : constant; k_mkR : constant list; k_MS : constant;
  c_zpos : constructor; c_zneg : constructor; c_z0 : constructor; c_bv : constructor; c_xO : constructor;
  c_tnode : constructor; c_some : constructor;
  mutable ann : constr option }.

Ltac2 const_set (l : Std.reference list) : constant FSet.t :=
  List.fold_left (fun s r => FSet.add (kof r) s) (FSet.empty FSet.Tags.constant_tag) l.

Ltac2 mkR_consts () : constant list :=
  List.map_filter (fun r => match r with Std.ConstRef k => Some k | _ => None end) (Env.expand [@Frame; @mkR]).

Ltac2 mk_ctx () : diet_ctx := {
  bad := List.fold_left (fun s k => FSet.add k s) (const_set [
    reference:(bv_add); reference:(bv_sub); reference:(bv_mul); reference:(bv_and); reference:(bv_or); reference:(bv_xor);
    reference:(bv_not); reference:(bv_opp); reference:(bv_shiftl); reference:(bv_shiftr); reference:(bv_ashiftr);
    reference:(bv_concat); reference:(bv_zero_extend); reference:(bv_sign_extend);
    reference:(bv_signed); reference:(bv_wrap); reference:(bv_swrap);
    reference:(low32); reference:(alu64); reference:(alu32); reference:(mul_div);
    reference:(w0); reference:(w1); reference:(ret_pc); reference:(nan_box); reference:(btgt); reference:(zxb);
    reference:(v_addi); reference:(v_add); reference:(v_sub); reference:(v_mul); reference:(v_andi); reference:(v_ori); reference:(v_xori);
    reference:(v_and); reference:(v_or); reference:(v_xor); reference:(v_slli); reference:(v_srli); reference:(v_srai);
    reference:(v_sll); reference:(v_srl); reference:(v_sra); reference:(v_lui); reference:(v_auipc);
    reference:(v_addiw); reference:(v_slliw); reference:(v_srliw); reference:(v_sraiw); reference:(v_addw); reference:(v_subw);
    reference:(v_sllw); reference:(v_srlw); reference:(v_sraw); reference:(v_mulh); reference:(v_mulhsu); reference:(v_mulhu); reference:(v_mulw);
    reference:(v_slt); reference:(v_sltu); reference:(v_slti); reference:(v_sltiu);
    reference:(reg_get); reference:(bvmap_set); reference:(bvmap_get); reference:(tget); reference:(tset); reference:(is_x0);
    reference:(lift_result); reference:(interp_eff); reference:(interp_eff_accesses); reference:(drop_access_report); reference:(access_value);
    reference:(accessed_ranges); reference:(exec); reference:(with_pc); reference:(with_regs); reference:(with_fregs); reference:(with_fcsr);
    reference:(with_resv); reference:(rget); reference:(rset); reference:(fget); reference:(fset); reference:(c_regs); reference:(c_fregs);
    reference:(c_pc); reference:(c_fcsr); reference:(c_resv); reference:(MS_of_core); reference:(load_val); reference:(store_val);
    reference:(branch_taken); reference:(inval_resv); reference:(width_bytes); reference:(accrue);
    reference:(fari_d); reference:(fcmp_d); reference:(fari_s); reference:(fcmp_s);
    reference:(ov_read_bytes); reference:(write_to_mem); reference:(Z_to_le_bytes) ]) (mkR_consts ());
  zbin := const_set [ reference:(Z.add); reference:(Z.sub); reference:(Z.mul); reference:(Z.shiftl); reference:(Z.shiftr);
    reference:(Z.land); reference:(Z.lor); reference:(Z.lxor); reference:(Z.modulo); reference:(Z.pow); reference:(Z.div) ];
  k_ztobv := kof reference:(Z_to_bv); k_unsigned := kof reference:(bv_unsigned); k_sext := kof reference:(sext); k_zext := kof reference:(zext);
  k_lbw := kof reference:(le_bytes_to_word); z_2p64 := constr:(18446744073709551616%Z); k_zadd := kof reference:(Z.add);
  k_zmod := kof reference:(Z.modulo); k_zshiftr := kof reference:(Z.shiftr); k_mkR := mkR_consts (); k_MS := kof reference:(MS);
  c_zpos := cof reference:(Zpos); c_zneg := cof reference:(Zneg); c_z0 := cof reference:(Z0); c_bv := cof reference:(BV);
  c_xO := cof reference:(xO); c_tnode := cof reference:(TNode); c_some := cof reference:(Some); ann := None }.

Ltac2 zlit (x : diet_ctx) (c : constr) : bool := is_z_lit (x.(c_zpos)) (x.(c_zneg)) (x.(c_z0)) c.

Ltac2 head_is (k : constant) (c : constr) : bool := let (f, _) := head_args c in is_constant k f.

Ltac2 rec inert (x : diet_ctx) (c : constr) : bool :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.Var _ => true
  | Constr.Unsafe.Rel _ => true
  | Constr.Unsafe.Constructor k _ => Bool.neg (Constructor.equal k (x.(c_bv)))
  | Constr.Unsafe.Ind _ _ => true
  | Constr.Unsafe.Sort _ => true
  | Constr.Unsafe.Constant k _ => Bool.neg (FSet.mem k (x.(bad)))
  | Constr.Unsafe.Lambda b c1 => if inert x (Constr.Binder.type b) then inert x c1 else false
  | Constr.Unsafe.Prod b c1 => if inert x (Constr.Binder.type b) then inert x c1 else false
  | Constr.Unsafe.App f a =>
      match Constr.Unsafe.kind f with
      | Constr.Unsafe.Constant k _ =>
          if FSet.mem k (x.(bad)) then false
          else if Constant.equal k (x.(k_unsigned)) then
            (if Int.equal (Array.length a) 2 then
               (let t := Array.get a 1 in if head_is (x.(k_ztobv)) t then false else Bool.and (inert x (Array.get a 0)) (inert x t))
             else false)
          else if Constant.equal k (x.(k_ztobv)) then
            (if Int.equal (Array.length a) 2 then
               (let n := Array.get a 0 in let t := Array.get a 1 in
                if zlit x t then
                  (match Constr.Unsafe.kind t with
                   | Constr.Unsafe.App f' a' => if is_constructor (x.(c_zpos)) f' then Int.le (pos_bits (Array.get a' 0)) 64 else false
                   | _ => true end)
                else if head_is (x.(k_unsigned)) t then
                  (let (_, ua) := head_args t in
                   if Int.equal (Array.length ua) 2 then
                     (let v := Array.get ua 1 in
                      if Constr.is_var v then
                        (let (_, ta) := head_args (Constr.type v) in
                         if Int.equal (Array.length ta) 1 then Bool.neg (Constr.equal (Array.get ta 0) n) else false)
                      else false)
                   else false)
                else if head_is (x.(k_zmod)) t then
                  (let (_, ma) := head_args t in
                   if Int.equal (Array.length ma) 2 then
                     (let md := Array.get ma 1 in
                      if zlit x md then (if Constr.equal md (x.(z_2p64)) then false else Bool.and (inert x n) (inert x t)) else false)
                   else false)
                else if Bool.neg (inert x n) then false
                else inert x t)
             else false)
          else if Constant.equal k (x.(k_lbw)) then
            (if Int.equal (Array.length a) 1 then Constr.is_var (Array.get a 0) else false)
          else if Bool.or (Constant.equal k (x.(k_sext))) (Constant.equal k (x.(k_zext))) then
            (if Array.for_all (inert x) a then
               (let t := Array.get a (Int.sub (Array.length a) 1) in
                if head_is (x.(k_ztobv)) t then (let (_, za) := head_args t in if Int.equal (Array.length za) 2 then Bool.neg (zlit x (Array.get za 1)) else false) else true)
             else false)
          else if FSet.mem k (x.(zbin)) then
            (if Int.equal (Array.length a) 2 then
               (let p := Array.get a 0 in let q := Array.get a 1 in
                if Bool.and (zlit x p) (zlit x q) then false
                else if Bool.and (Constant.equal k (x.(k_zadd))) (is_constructor (x.(c_z0)) q) then false
                else if Bool.and (Constant.equal k (x.(k_zadd))) (Bool.and (zlit x q) (head_is (x.(k_zadd)) p)) then
                  (let (_, pa) := head_args p in
                   if Int.equal (Array.length pa) 2 then (if zlit x (Array.get pa 1) then false else Bool.and (inert x p) (inert x q)) else false)
                else if Bool.and (Constant.equal k (x.(k_zshiftr))) (Bool.or (head_is (x.(k_zmod)) p) (head_is (kof reference:(Z.land)) p)) then false
                else Bool.and (inert x p) (inert x q))
             else false)
          else Array.for_all (inert x) a
      | Constr.Unsafe.Constructor k _ =>
          if Constructor.equal k (x.(c_bv)) then false else
          (let n := Array.length a in
           let rec go (j : int) : bool :=
             if Int.ge j n then true else
             (let t := Array.get a j in
              let ok :=
                if Int.equal j 0 then
                  (match x.(ann) with
                   | Some t0 => if Constr.equal t0 t then true else inert x t
                   | None =>
                       if inert x t then
                         ((match Constr.Unsafe.kind t with
                           | Constr.Unsafe.App h _ => (match Constr.Unsafe.kind h with Constr.Unsafe.Ind _ _ => (x.(ann) := Some t) | _ => () end)
                           | _ => () end); true)
                       else false end)
                else inert x t in
              if ok then go (Int.add j 1) else false) in
           go 0)
      | Constr.Unsafe.Ind _ _ => Array.for_all (inert x) a
      | Constr.Unsafe.Var _ => Array.for_all (inert x) a
      | Constr.Unsafe.Rel _ => Array.for_all (inert x) a
      | _ => false
      end
  | _ => false
  end.

Ltac2 rec find_bad (x : diet_ctx) (c : constr) : constr option :=
  if inert x c then None else
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.App _ a =>
      let r := Array.fold_left (fun acc t => match acc with Some _ => acc | None => find_bad x t end) None a in
      (match r with Some _ => r | None => Some c end)
  | Constr.Unsafe.Lambda b c1 => (match find_bad x (Constr.Binder.type b) with Some r => Some r | None => (match find_bad x c1 with Some r => Some r | None => Some c end) end)
  | Constr.Unsafe.Prod b c1 => (match find_bad x (Constr.Binder.type b) with Some r => Some r | None => (match find_bad x c1 with Some r => Some r | None => Some c end) end)
  | _ => Some c
  end.

Ltac2 z_to_int_opt (x : diet_ctx) (c : constr) : int option :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.Constructor k _ => if Constructor.equal k (x.(c_z0)) then Some 0 else None
  | Constr.Unsafe.App f a =>
      if is_constructor (x.(c_zpos)) f then
        (let rec go (p : constr) : int :=
           match Constr.Unsafe.kind p with
           | Constr.Unsafe.App g b =>
               let r := go (Array.get b 0) in
               if is_constructor (x.(c_xO)) g then Int.mul 2 r else Int.add (Int.mul 2 r) 1
           | _ => 1
           end in Some (go (Array.get a 0)))
      else None
  | _ => None
  end.

Ltac2 instr_regs (x : diet_ctx) (i : constr) : int list :=
  let (_, args) := head_args i in
  Array.fold_left (fun acc a =>
      match Constr.Unsafe.kind a with
      | Constr.Unsafe.App f b =>
          if Bool.and (is_constructor (x.(c_bv)) f) (Int.equal (Array.length b) 3) then
            (match z_to_int_opt x (Array.get b 1) with
             | Some r =>
                 (match Constr.Unsafe.kind (Array.get b 0) with
                  | Constr.Unsafe.App _ nb => if Int.equal (pos_bits (Array.get nb 0)) 3 then r :: acc else acc
                  | _ => acc end)
             | None => acc end)
          else acc
      | _ => acc
      end) [] args.

Ltac2 Type diet_st := {
  avoid : constr option;
  mutable made : ident list;
  mutable tyv : (constr * constr) option;
  mutable saved : int }.

Ltac2 diet_prefix () : ident := @dietR.

Ltac2 abstract_part (st : diet_st) (v : constr) : constr :=
  let id := (if diet_debug then Control.time (Some "diet fresh") else (fun f => f ())) (fun () => Fresh.in_goal (diet_prefix ())) in
  (if diet_debug then Control.time (Some "diet pose") else (fun f => f ())) (fun () => Std.pose (Some id) v);
  st.(made) := id :: st.(made);
  Constr.Unsafe.make (Constr.Unsafe.Var id).

Ltac2 rec occurs (c : constr) (t : constr) : bool :=
  if Constr.equal c t then true else
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.App f a => if occurs c f then true else Array.exist (occurs c) a
  | Constr.Unsafe.Lambda b c1 => if occurs c (Constr.Binder.type b) then true else occurs c c1
  | Constr.Unsafe.Prod b c1 => if occurs c (Constr.Binder.type b) then true else occurs c c1
  | _ => false
  end.

Ltac2 hideable (x : diet_ctx) (st : diet_st) (v : constr) : bool :=
  if inert x v then (match st.(avoid) with Some c => Bool.neg (occurs c v) | None => true end) else false.

Ltac2 try_abs (x : diet_ctx) (st : diet_st) (v : constr) : constr :=
  if Constr.is_var v then v
  else if Int.lt (size_upto (diet_min_size) v) (diet_min_size) then v
  else if hideable x st v then abstract_part st v
  else ((if diet_debug then (match find_bad x v with Some b => printf "diet: not inert: %t" b | None => printf "diet: part mentions the condition" end) else ()); v).

Ltac2 abs_ty (st : diet_st) (t : constr) : constr :=
  if Bool.neg diet_types then t else
  match st.(tyv) with
  | Some p => let (body, var) := p in if Constr.equal body t then var else t
  | None =>
      if Constr.is_var t then t else
      (let var := abstract_part st t in st.(tyv) := Some (t, var); var)
  end.

Ltac2 abs_slot (x : diet_ctx) (st : diet_st) (is_active : bool) (o : constr) : constr :=
  match Constr.Unsafe.kind o with
  | Constr.Unsafe.App hs sa =>
      if Bool.and (is_constructor (x.(c_some)) hs) (Int.equal (Array.length sa) 2) then
        (let ty := abs_ty st (Array.get sa 0) in
         let v := Array.get sa 1 in
         let v' := if is_active then v else try_abs x st v in
         Constr.Unsafe.make (Constr.Unsafe.App hs (Array.of_list [ty; v'])))
      else o
  | _ => o
  end.

Ltac2 holds_active (active : int list) (key : int) (bit : int) : bool :=
  List.exist (fun r => let k := Int.add r 1 in Bool.and (Int.equal (Int.mod k bit) key) (Int.ge k bit)) active.

Ltac2 rec abs_tree (x : diet_ctx) (st : diet_st) (active : int list) (key : int) (bit : int) (t : constr) : constr :=
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.App h a =>
      if Bool.and (is_constructor (x.(c_tnode)) h) (Int.equal (Array.length a) 4) then
        (let on_path := holds_active active key bit in
         if Bool.and (Bool.neg on_path) (hideable x st t) then abstract_part st t
         else
           (let l := Array.get a 1 in let o := Array.get a 2 in let r := Array.get a 3 in
            let ty := if on_path then abs_ty st (Array.get a 0) else Array.get a 0 in
            let o' := abs_slot x st (List.mem Int.equal (Int.sub (Int.add key bit) 1) active) o in
            let l' := abs_tree x st active key (Int.mul 2 bit) l in
            let r' := abs_tree x st active (Int.add key bit) (Int.mul 2 bit) r in
            Constr.Unsafe.make (Constr.Unsafe.App h (Array.of_list [ty; l'; o'; r']))))
      else t
  | _ => t
  end.

Ltac2 abs_regs (x : diet_ctx) (st : diet_st) (active : int list) (r : constr) : constr :=
  let (h, a) := head_args r in
  if Bool.and (List.exist (fun k => is_constant k h) (x.(k_mkR))) (Int.equal (Array.length a) 31) then
    Constr.Unsafe.make (Constr.Unsafe.App h (Array.mapi (fun k v => if List.mem Int.equal (Int.add k 1) active then v else try_abs x st v) a))
  else abs_tree x st active 0 1 r.

Ltac2 diet_open_gen (i : constr option) (avoid : constr option) : unit :=
  let x := (if diet_debug then Control.time (Some "diet mk_ctx") else (fun f => f ())) (fun () => mk_ctx ()) in
  let g := Control.goal () in
  let (gh, ga) := head_args g in
  let n := Array.length ga in
  if Int.lt n 2 then Control.zero Diet_skip else
  let ms := Array.get ga (Int.sub n 1) in
  let (mh, ma) := head_args ms in
  if Bool.neg (Bool.and (is_constant (x.(k_MS)) mh) (Int.equal (Array.length ma) 7)) then Control.zero Diet_skip else
  let active := match i with Some i => instr_regs x i | None => [] end in
  let st : diet_st := { avoid := avoid; made := []; tyv := None; saved := 0 } in
  let r' := (if diet_debug then Control.time (Some "diet abs_regs") else (fun f => f ())) (fun () => abs_regs x st active (Array.get ma 0)) in
  let q' := try_abs x st (Array.get ga (Int.sub n 2)) in
  match st.(made) with
  | [] => ()
  | _ =>
    let ma' := Array.copy ma in Array.set ma' 0 r';
    let ga' := Array.copy ga in
    Array.set ga' (Int.sub n 1) (Constr.Unsafe.make (Constr.Unsafe.App mh ma'));
    Array.set ga' (Int.sub n 2) q';
    let g' := Constr.Unsafe.make (Constr.Unsafe.App gh ga') in
    (if diet_debug then printf "diet_open: %i parts, goal %i -> %i nodes" (List.length (st.(made))) (size_upto 1000000 g) (size_upto 1000000 g') else ());
    (if diet_debug then Control.time (Some "diet open change") else (fun f => f ()))
      (fun () => Std.change None (fun _ => g') { Std.on_hyps := Some []; Std.on_concl := Std.AllOccurrences })
  end.

Ltac2 rec subst_vars (m : (ident * constr) list) (c : constr) : constr :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.Var id =>
      (match List.find_opt (fun p => Ident.equal (fst p) id) m with Some p => subst_vars m (snd p) | None => c end)
  | Constr.Unsafe.App f a => Constr.Unsafe.make (Constr.Unsafe.App (subst_vars m f) (Array.map (subst_vars m) a))
  | Constr.Unsafe.Cast c1 k c2 => Constr.Unsafe.make (Constr.Unsafe.Cast (subst_vars m c1) k (subst_vars m c2))
  | Constr.Unsafe.Prod b c1 => Constr.Unsafe.make (Constr.Unsafe.Prod (Constr.Binder.unsafe_make (Constr.Binder.name b) (Constr.Binder.relevance b) (subst_vars m (Constr.Binder.type b))) (subst_vars m c1))
  | Constr.Unsafe.Lambda b c1 => Constr.Unsafe.make (Constr.Unsafe.Lambda (Constr.Binder.unsafe_make (Constr.Binder.name b) (Constr.Binder.relevance b) (subst_vars m (Constr.Binder.type b))) (subst_vars m c1))
  | Constr.Unsafe.LetIn b c1 c2 => Constr.Unsafe.make (Constr.Unsafe.LetIn (Constr.Binder.unsafe_make (Constr.Binder.name b) (Constr.Binder.relevance b) (subst_vars m (Constr.Binder.type b))) (subst_vars m c1) (subst_vars m c2))
  | Constr.Unsafe.Case ci ret iv c1 brs =>
      let (retc, rel) := ret in
      Constr.Unsafe.make (Constr.Unsafe.Case ci (subst_vars m retc, rel) iv (subst_vars m c1) (Array.map (subst_vars m) brs))
  | Constr.Unsafe.Proj p r c1 => Constr.Unsafe.make (Constr.Unsafe.Proj p r (subst_vars m c1))
  | Constr.Unsafe.Evar e a => Constr.Unsafe.make (Constr.Unsafe.Evar e (Array.map (subst_vars m) a))
  | _ => c
  end.

Ltac2 rec stuck (x : diet_ctx) (c : constr) : bool :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.Fix _ _ _ _ => true
  | Constr.Unsafe.Constant k _ => Bool.or (Constant.equal k (kof reference:(tget))) (Constant.equal k (kof reference:(tset)))
  | Constr.Unsafe.App f a => if stuck x f then true else Array.exist (stuck x) a
  | Constr.Unsafe.Case _ _ _ c1 brs => if stuck x c1 then true else Array.exist (stuck x) brs
  | _ => false
  end.

Ltac2 has_prefix (p : string) (s : string) : bool :=
  let n := String.length p in
  if Int.lt (String.length s) n then false else
  let rec go (k : int) : bool := if Int.ge k n then true else if Char.equal (String.get p k) (String.get s k) then go (Int.add k 1) else false in
  go 0.

Ltac2 diet_defs () : (ident * constr) list :=
  List.map_filter (fun h => let (id, body, _) := h in
      match body with
      | Some b => if has_prefix "dietR" (Ident.to_string id) then Some (id, b) else None
      | None => None end) (Control.hyps ()).

Ltac2 diet_close () : unit :=
  let m := diet_defs () in
  match m with
  | [] => ()
  | _ =>
    let x := mk_ctx () in
    let g := Control.goal () in
    (let (_, ga) := head_args g in
     let n := Array.length ga in
     if Int.ge n 1 then
       (let (_, ma) := head_args (Array.get ga (Int.sub n 1)) in
        if Int.ge (Array.length ma) 1 then (if stuck x (Array.get ma 0) then Control.zero Diet_stuck else ()) else ())
     else ());
    let g' := subst_vars m g in
    Std.change None (fun _ => g') { Std.on_hyps := Some []; Std.on_concl := Std.AllOccurrences };
    List.iter (fun p => let (id, _) := p in
        match Control.case (fun () => Std.clear [id]) with
        | Val _ => ()
        | Err _ => ltac1:(x |- subst x) (Ltac1.of_ident id)
        end) m
  end.

Ltac2 diet_open_safe (i : constr option) (avoid : constr option) : unit :=
  match Control.case (fun () => diet_open_gen i avoid) with
  | Val _ => ()
  | Err _ => ()
  end.

Ltac diet_open i := let f := ltac2:(i |- Control.enter (fun () => diet_open_safe (Ltac1.to_constr i) None)) in f i.
Ltac diet_open_cond c := let f := ltac2:(c |- Control.enter (fun () => diet_open_safe None (Ltac1.to_constr c))) in f c.
Ltac diet_close := ltac2:(Control.enter (fun () => diet_close ())).

Ltac diet_rhs_open := lazymatch goal with |- @eq _ _ ?r => set (drhs_diet := r) | _ => idtac end.
Ltac2 diet_rhs_close () : unit :=
  let m := List.map_filter (fun h => let (id, body, _) := h in
      match body with
      | Some b => if Ident.equal id @drhs_diet then Some (id, b) else None
      | None => None end) (Control.hyps ()) in
  match m with
  | [] => ()
  | _ =>
    let g' := subst_vars m (Control.goal ()) in
    Std.change None (fun _ => g') { Std.on_hyps := Some []; Std.on_concl := Std.AllOccurrences };
    Std.clear [@drhs_diet]
  end.
Ltac diet_rhs_close := ltac2:(Control.enter (fun () => diet_rhs_close ())).

Ltac2 Type exn ::= [ Diet_captured ((constr * (ident * constr option * constr) list) list) ].
Ltac2 capture (t : unit -> unit) : ((constr * (ident * constr option * constr) list) list) option :=
  match Control.case (fun () =>
          t ();
          let acc : (constr * (ident * constr option * constr) list) list ref := { contents := [] } in
          Control.enter (fun () => acc.(contents) := (Control.goal (), Control.hyps ()) :: acc.(contents));
          Control.zero (Diet_captured (List.rev (acc.(contents))))) with
  | Val _ => None
  | Err e => match e with Diet_captured l => Some l | _ => (if diet_debug then printf "diet capture: %a" (fun () m => m) (Message.of_exn e) else ()); None end
  end.

Ltac2 hyp_equal (a : ident * constr option * constr) (b : ident * constr option * constr) : bool :=
  let (i1, b1, t1) := a in let (i2, b2, t2) := b in
  if Ident.equal i1 i2 then
    (if Constr.equal t1 t2 then
       (match b1 with
        | Some x => (match b2 with Some y => Constr.equal x y | None => false end)
        | None => (match b2 with Some _ => false | None => true end) end)
     else false)
  else false.

Ltac2 rec list_equal (f : 'a -> 'a -> bool) (l1 : 'a list) (l2 : 'a list) : bool :=
  match l1 with
  | [] => (match l2 with [] => true | _ => false end)
  | a :: r1 => (match l2 with [] => false | b :: r2 => if f a b then list_equal f r1 r2 else false end)
  end.

Ltac2 rec first_diff (l1 : (ident * constr option * constr) list) (l2 : (ident * constr option * constr) list) : message :=
  match l1 with
  | [] => (match l2 with [] => Message.of_string "(none)" | h :: _ => let (i, _, _) := h in Message.concat (Message.of_string "extra hyp in NEW: ") (Message.of_ident i) end)
  | a :: r1 =>
      (match l2 with
       | [] => let (i, _, _) := a in Message.concat (Message.of_string "extra hyp in OLD: ") (Message.of_ident i)
       | b :: r2 => if hyp_equal a b then first_diff r1 r2 else
                    (let (i, _, t1) := a in let (j, _, t2) := b in
                     Message.concat (Message.of_string "hyp differs: ")
                       (Message.concat (Message.of_ident i) (Message.concat (Message.of_string " : ")
                       (Message.concat (Message.of_constr t1) (Message.concat (Message.of_string "  VS  ")
                       (Message.concat (Message.of_ident j) (Message.concat (Message.of_string " : ") (Message.of_constr t2)))))))) end)
  end.

Ltac2 diet_dual (old : unit -> unit) (new : unit -> unit) : unit :=
  let r1 := capture old in
  let r2 := capture new in
  (match r1 with
   | None => (match r2 with None => () | Some _ => printf "DIET-MISMATCH old engine fails, new succeeds" end)
   | Some l1 =>
       (match r2 with
        | None => printf "DIET-MISMATCH new engine fails, old succeeds"
        | Some l2 =>
            if Bool.neg (Int.equal (List.length l1) (List.length l2)) then printf "DIET-MISMATCH number of goals %i vs %i" (List.length l1) (List.length l2)
            else
              List.iter2 (fun a b =>
                  let (g1, h1) := a in let (g2, h2) := b in
                  if Bool.neg (Constr.equal g1 g2) then printf "DIET-MISMATCH goal differs: OLD %t NEW %t" g1 g2
                  else if Bool.neg (list_equal hyp_equal h1 h2) then printf "DIET-MISMATCH %a" (fun () m => m) (first_diff h1 h2)
                  else printf "DIET-OK") l1 l2 end) end);
  old ().

Ltac diet_dual old new := let f := ltac2:(o n |- diet_dual (fun () => Ltac1.run o) (fun () => Ltac1.run n)) in f old new.

Ltac2 is_closed_zlit (c : constr) : bool := is_z_lit (cof reference:(Zpos)) (cof reference:(Zneg)) (cof reference:(Z0)) c.
Ltac diet_is_zlit z :=
  let f := ltac2:(z |- match Ltac1.to_constr z with
                       | Some c => if is_closed_zlit c then () else Control.zero (Tactic_failure None)
                       | None => Control.zero (Tactic_failure None) end) in f z.

Ltac2 Type exn ::= [ ExElim_skip ].

Ltac2 ex_elim_lemma (k : int) : constr option :=
  let nm := Option.get (Ident.of_string (String.app "ex_elim_" (Message.to_string (Message.of_int k)))) in
  match Env.expand [@ExElim; nm] with
  | r :: _ => Some (Env.instantiate r)
  | [] => None
  end.

Ltac2 rec peel (j : int) (t : constr) (tys : constr list) (bs : binder list) : constr list * binder list * constr :=
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.App h a =>
      if Bool.and (Int.equal (Array.length a) 2)
                  (match Constr.Unsafe.kind h with Constr.Unsafe.Ind i _ => Ind.equal i (match reference:(ex) with Std.IndRef i' => i' | _ => Control.throw ExElim_skip end) | _ => false end) then
        (match Constr.Unsafe.kind (Array.get a 1) with
         | Constr.Unsafe.Lambda b body =>
             let ty := Array.get a 0 in
             if Constr.Unsafe.closedn 0 ty then peel (Int.add j 1) body (ty :: tys) (b :: bs)
             else (tys, bs, t)
         | _ => (tys, bs, t) end)
      else (tys, bs, t)
  | _ => (tys, bs, t)
  end.

Ltac2 rec mk_lams (bs : binder list) (body : constr) : constr :=
  match bs with
  | [] => body
  | b :: rest => mk_lams rest (Constr.Unsafe.make (Constr.Unsafe.Lambda b body))
  end.

Ltac2 ex_elim_hyp (po : ident) : unit :=
  let t := Constr.type (Control.hyp po) in
  let t' := Std.eval_hnf t in
  let (tys, bs, body) := peel 0 t' [] [] in
  let k := List.length tys in
  if Int.lt k 2 then Control.zero ExElim_skip else
  match ex_elim_lemma k with
  | None => Control.zero ExElim_skip
  | Some lem =>
      let g := Control.goal () in
      let p := mk_lams bs body in
      let args := List.append (List.rev tys) [p; g; Control.hyp po] in
      let c0 := Constr.Unsafe.make (Constr.Unsafe.App lem (Array.of_list args)) in
      let c := match Constr.Unsafe.check c0 with Val c' => c' | Err _ => Control.zero ExElim_skip end in
      ltac1:(c |- apply c) (Ltac1.of_constr c);
      Std.clear [po];
      let rec intro_n (n : int) (acc : constr list) : constr list :=
        if Int.le n 0 then acc else
        (let x := Fresh.in_goal @x in Std.intros false [Std.IntroNaming (Std.IntroIdentifier x)];
         intro_n (Int.sub n 1) (Control.hyp x :: acc)) in
      let xs := intro_n k [] in
      Std.intros false [Std.IntroNaming (Std.IntroIdentifier po)];
      let ty := Constr.Unsafe.substnl xs 0 body in
      Std.change None (fun _ => ty) { Std.on_hyps := Some [(po, Std.AllOccurrences, Std.InHypTypeOnly)]; Std.on_concl := Std.NoOccurrences }
  end.

Ltac ex_elim_hyp po :=
  let f := ltac2:(po |- Control.enter (fun () =>
             match Ltac1.to_ident po with
             | Some id => ex_elim_hyp id
             | None =>
               (match Ltac1.to_constr po with
                | Some c => (match Constr.Unsafe.kind c with Constr.Unsafe.Var id => ex_elim_hyp id | _ => printf "ex_elim: not a var"; Control.zero ExElim_skip end)
                | None =>
                  (match Ltac1.to_intro_pattern po with
                   | Some ip => (match ip with
                                 | Std.IntroNaming n => (match n with Std.IntroIdentifier id => ex_elim_hyp id | _ => Control.zero ExElim_skip end)
                                 | _ => Control.zero ExElim_skip end)
                   | None => Control.zero ExElim_skip end) end) end)) in f po.


Ltac diet_mode := constr:(1%nat).

Ltac diet_run plain windowed :=
  let md := diet_mode in
  lazymatch md with
  | 0%nat => plain
  | 1%nat => first [ windowed | plain ]
  | _ => diet_dual plain windowed
  end.

Ltac nc_beta_iota := lazymatch goal with |- ?G => let G' := eval cbv beta iota in G in lazymatch G' with G => idtac | _ => change_no_check G' end end.
Ltac nc_iota := lazymatch goal with |- ?G => let G' := eval cbv iota in G in lazymatch G' with G => idtac | _ => change_no_check G' end end.

Ltac diet_size := ltac2:(Control.enter (fun () => printf "diet goal size: %i" (size_upto 100000000 (Control.goal ())))).
Ltac diet_capture_test t :=
  let f := ltac2:(o |- match capture (fun () => Ltac1.run o) with Some _ => printf "diet capture: ok" | None => printf "diet capture: FAILED" end) in f t.
End StepDiet.

Module StepFast.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem Cells Exec
  MachineStepsAndNumberGoals.Step OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Frame.
Import Ltac2.Ltac2 Ltac2.Printf.
Import Ltac2.Bool.
Unset Lia Cache.
Unset Nia Cache.
Import Ltac2.Bool.BoolNotations.
Import ListNotations.
Open Scope bv_scope.
Set Default Proof Mode "Classic".

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Fixpoint interp_eff0 (segs : list Segment) (t : eff) (m : word -> option byte)
    : machine_result (core * (word -> option byte)) :=
  match t with
  | EDone c => MachineOk (c, m)
  | EEbreak _ | EFault _ | EDefinedIllegal _ => MachineFault
  | EIllegal _ | EEcall _ => MachineUnmodeled
  | ELoad n a k =>
      match ov_read_bytes segs m a (width_bytes n) with
      | Some bs => interp_eff0 segs (k (bv_extract 0 n (le_bytes_to_word bs))) m
      (* linux-process-semantics' interp_eff_accesses answers a failed load
         that meets the vvar pages MachineUnmodeled, every other failed load MachineFault *)
      | None => if range_meets_vvar segs a (width_bytes n) then MachineUnmodeled else MachineFault
      end
  | EStore n a v k =>
      if store_ok segs m a (width_bytes n)
      then interp_eff0 segs k (write_to_mem m a (Z_to_le_bytes (width_bytes n) (bv_unsigned v)))
      else MachineFault
  end.

Lemma interp_eff_eq0 : forall segs t m, interp_eff segs t m = interp_eff0 segs t m.
Proof.
  intros segs t. unfold interp_eff.
  induction t as [c|c|c|c|c|c|n a k IH|n a v k IH]; intros m; cbn [interp_eff_accesses interp_eff0 drop_access_report];
    try reflexivity.
  - destruct (ov_read_bytes segs m a (width_bytes n)) as [bs|];
      [|destruct (range_meets_vvar segs a (width_bytes n)); reflexivity].
    rewrite <- IH. destruct (interp_eff_accesses segs (k _) m) as [r| |]; reflexivity.
  - destruct (store_ok segs m a (width_bytes n)); [|reflexivity].
    rewrite <- IH. destruct (interp_eff_accesses segs k _) as [r| |]; reflexivity.
Qed.

Definition cells_reach (cs : list cell) (z : Z) : bool := Z.leb z (Z.of_nat (cells_size cs)).


Lemma sf_evt_step : forall segs (Q : machine_state -> Prop) R F pc fc rv m ro w i sz ms1,
  fetch_word segs pc = Some w -> is_ecall w = false -> decode_any w = Some (i, sz) ->
  lift_result ro (interp_eff0 segs (exec (Z_to_bv 64 sz) i (Core R F pc fc rv)) m) = MachineOk ms1 ->
  evt segs Q ms1 -> evt segs Q (MS R F pc fc rv m ro).
Proof.
  intros segs Q R F pc fc rv m ro w i sz ms1 Hf He Hd Hx K.
  eapply evt_step; [ | exact K ]. split; [reflexivity|].
  rewrite (step_gen segs R F pc fc rv m ro w i sz Hf He Hd). rewrite interp_eff_eq0. exact Hx.
Qed.

Definition sf_load_goal segs (m : word -> option byte) (a : word) (n : nat) (f : list byte -> word) : option word :=
  match ov_read_bytes segs m a n with Some bs => Some (f bs) | None => None end.

Lemma sf_install_load : forall segs (ro m : word -> option byte) (a : word) (n : nat) (f : list byte -> word) (v : word)
    (K : word -> machine_result (core * (word -> option byte))) (r : machine_result machine_state),
  sf_load_goal segs m a n f = Some v ->
  lift_result ro (K v) = r ->
  (* the failed-load branch as the interp_eff0 mirror states it *)
  lift_result ro (match ov_read_bytes segs m a n with Some bs => K (f bs)
                  | None => if range_meets_vvar segs a n then MachineUnmodeled else MachineFault end) = r.
Proof.
  intros segs ro m a n f v K r H1 H2. unfold sf_load_goal in H1. destruct (ov_read_bytes segs m a n); [|discriminate].
  injection H1 as <-. exact H2.
Qed.

Definition sf_store_goal segs (m : word -> option byte) (a : word) (n : nat) (bs : list byte) : option (word -> option byte) :=
  if store_ok segs m a n then Some (write_to_mem m a bs) else None.

Lemma sf_install_store : forall segs (ro m : word -> option byte) (a : word) (n : nat) (bs : list byte)
    (m' : word -> option byte) (K : (word -> option byte) -> machine_result (core * (word -> option byte)))
    (r : machine_result machine_state),
  sf_store_goal segs m a n bs = Some m' ->
  lift_result ro (K m') = r ->
  lift_result ro (if store_ok segs m a n then K (write_to_mem m a bs) else MachineFault) = r.
Proof.
  intros segs ro m a n bs m' K r H1 H2. unfold sf_store_goal in H1. destruct (store_ok segs m a n); [|discriminate].
  injection H1 as <-. exact H2.
Qed.


Lemma sf_load8_direct : forall segs (m : word -> option byte) A cs kn (v a : word),
  rw_cells segs m A cs -> cell_at cs kn = Some (C8 v) -> a = wa (A + Z.of_nat kn) ->
  sf_load_goal segs m a 8 (fun bs => @bv_extract 64 0 64 (le_bytes_to_word bs)) = Some v.
Proof.
  intros segs m A cs kn v a H Hc Ha. unfold sf_load_goal.
  rewrite (rw_cells_read_at segs m A cs kn (C8 v) 8 a H Hc eq_refl Ha). cbn [cbytes]. rewrite load_u64. reflexivity.
Qed.
Lemma sf_store8_direct : forall segs (m : word -> option byte) A cs kn c0 (a v : word),
  rw_cells segs m A cs -> cell_at cs kn = Some c0 -> 8%nat = csize c0 -> a = wa (A + Z.of_nat kn) ->
  sf_store_goal segs m a 8 (Z_to_le_bytes 8 (@bv_unsigned 64 v)) = Some (write_to_mem m (wa (A + Z.of_nat kn)) (le8 v)).
Proof.
  intros segs m A cs kn c0 a v H Hc Hn Ha. unfold sf_store_goal.
  rewrite (rw_cells_store_ok_at segs m A cs kn c0 8 a H Hc Hn Ha). rewrite store_bytes_8', Ha. reflexivity.
Qed.
Lemma sf_store8_direct0 : forall segs (m : word -> option byte) A cs kn c0 (a : word),
  rw_cells segs m A cs -> cell_at cs kn = Some c0 -> 8%nat = csize c0 -> a = wa (A + Z.of_nat kn) ->
  sf_store_goal segs m a 8 (Z_to_le_bytes 8 (@bv_unsigned 64 w0)) = Some (write_to_mem m (wa (A + Z.of_nat kn)) (Z_to_le_bytes 8 0)).
Proof.
  intros segs m A cs kn c0 a H Hc Hn Ha. unfold sf_store_goal.
  rewrite (rw_cells_store_ok_at segs m A cs kn c0 8 a H Hc Hn Ha). rewrite Ha. reflexivity.
Qed.
Lemma sf_ad1 : forall X c1 c2 n, c1 = (c2 + Z.of_nat n)%Z -> (X + c1 = X + c2 + Z.of_nat n)%Z.
Proof. intros X c1 c2 n ->. apply Z.add_assoc. Qed.
Lemma sf_ad2 : forall X c1 n, c1 = Z.of_nat n -> (X + c1 = X + Z.of_nat n)%Z.
Proof. intros X c1 n ->. reflexivity. Qed.
Lemma sf_ad3 : forall X c2 n, 0%Z = (c2 + Z.of_nat n)%Z -> (X = X + c2 + Z.of_nat n)%Z.
Proof. intros X c2 n H. rewrite <- Z.add_assoc, <- H. symmetry. apply Z.add_0_r. Qed.
Lemma sf_ad4 : forall X n, 0%Z = Z.of_nat n -> (X = X + Z.of_nat n)%Z.
Proof. intros X n H. rewrite <- H. symmetry. apply Z.add_0_r. Qed.
Lemma sf_addr_ztobv : forall (a : word) E e, a = Z_to_bv 64 E -> E = e -> a = wa e.
Proof. intros a E e -> ->. reflexivity. Qed.
Lemma sf_addr_var : forall (a x : word) e, a = x -> bv_unsigned x = e -> a = wa e.
Proof. intros a x e -> H. symmetry. apply wa_of_var. exact H. Qed.

Definition sf_exec_abs (sz : Z) (i : instr) (R0 F0 : bvmap 5 word) (PC0 : word) (FC0 : bv 32) (RV0 : option word) : eff :=
  exec (Z_to_bv 64 sz) i (Core R0 F0 PC0 FC0 RV0).

Lemma sf_evt_mem : forall segs (Q : machine_state -> Prop) R F pc fc rv (m m' ro : word -> option byte),
  m = m' -> evt segs Q (MS R F pc fc rv m' ro) -> evt segs Q (MS R F pc fc rv m ro).
Proof. intros; subst; assumption. Qed.

Lemma sf_btgt : forall (p t : Z) (n : N) (imm : bv n), t = (p + bv_signed imm)%Z ->
  (Z_to_bv 64 p + sext 64 imm : word) = Z_to_bv 64 t.
Proof.
  intros p t n imm ->. rewrite b_addsext. unfold v_addi. apply unsigned_Z_to_bv_add.
Qed.

Lemma sf_branch_pc : forall (b : bool) (p t f sz : Z) (n : N) (imm : bv n),
  t = (p + bv_signed imm)%Z -> f = (p + sz)%Z ->
  (if b then Z_to_bv 64 p + sext 64 imm else Z_to_bv 64 p + Z_to_bv 64 sz : word) =
  (if b then Z_to_bv 64 t else Z_to_bv 64 f).
Proof.
  intros b p t f sz n imm Ht Hf. rewrite (sf_btgt p t n imm Ht), lit_add_lit, <- Hf. reflexivity.
Qed.

Section Cong.
  Local Notation MR := (machine_result machine_state).
  Definition sf_cong1 (f : word -> MR) x1 y1 (H1 : x1 = y1) : f x1 = f y1 :=
    match H1 in _ = y return f x1 = f y with eq_refl => eq_refl end.
  Definition sf_cong2 (f : word -> word -> MR) x1 y1 x2 y2 (H1 : x1 = y1) (H2 : x2 = y2) : f x1 x2 = f y1 y2 :=
    eq_trans (sf_cong1 (fun a => f a x2) x1 y1 H1) (sf_cong1 (fun b => f y1 b) x2 y2 H2).
  Definition sf_cong3 (f : word -> word -> word -> MR) x1 y1 x2 y2 x3 y3 (H1 : x1 = y1) (H2 : x2 = y2) (H3 : x3 = y3)
    : f x1 x2 x3 = f y1 y2 y3 :=
    eq_trans (sf_cong2 (fun a b => f a b x3) x1 y1 x2 y2 H1 H2) (sf_cong1 (fun c => f y1 y2 c) x3 y3 H3).
  Definition sf_cong4 (f : word -> word -> word -> word -> MR) x1 y1 x2 y2 x3 y3 x4 y4
      (H1 : x1 = y1) (H2 : x2 = y2) (H3 : x3 = y3) (H4 : x4 = y4) : f x1 x2 x3 x4 = f y1 y2 y3 y4 :=
    eq_trans (sf_cong3 (fun a b c => f a b c x4) x1 y1 x2 y2 x3 y3 H1 H2 H3) (sf_cong1 (fun d => f y1 y2 y3 d) x4 y4 H4).
  Definition sf_cong5 (f : word -> word -> word -> word -> word -> MR) x1 y1 x2 y2 x3 y3 x4 y4 x5 y5
      (H1 : x1 = y1) (H2 : x2 = y2) (H3 : x3 = y3) (H4 : x4 = y4) (H5 : x5 = y5) : f x1 x2 x3 x4 x5 = f y1 y2 y3 y4 y5 :=
    eq_trans (sf_cong4 (fun a b c d => f a b c d x5) x1 y1 x2 y2 x3 y3 x4 y4 H1 H2 H3 H4) (sf_cong1 (fun e => f y1 y2 y3 y4 e) x5 y5 H5).
  Definition sf_refl (x : MR) : x = x := eq_refl.
  Definition sf_transMR (x y z : MR) (H1 : x = y) (H2 : y = z) : x = z := eq_trans H1 H2.
  Definition sf_congT {T : Type} (f : T -> MR) (x y : T) (H : x = y) : f x = f y :=
    match H in _ = y' return f x = f y' with eq_refl => eq_refl end.
End Cong.
Definition sf_trans {A : Type} (x y z : A) (H1 : x = y) (H2 : y = z) : x = z := eq_trans H1 H2.
Definition sf_pair_eq1 {A B : Type} (a a' : A) (b b' : B) (H : (a, b) = (a', b')) : a = a' :=
  f_equal fst H.
Definition sf_pair_eq2 {A B : Type} (a a' : A) (b b' : B) (H : (a, b) = (a', b')) : b = b' :=
  f_equal snd H.


Definition SF_probe {A : Type} (x : A) : Prop := True.

Ltac2 Type exn ::= [ SF_Captured (constr, (ident * constr option * constr) list) ].

Ltac2 sf_fail (s : string) := Control.zero (Tactic_failure (Some (Message.of_string s))).

Ltac2 sf_get (a : 'a array) (i : int) : 'a :=
  if Int.lt i (Array.length a) then (if Int.le 0 i then Array.get a i else sf_fail "index") else sf_fail "index".

Ltac2 mutable sf_debug : bool := false.
Ltac2 mutable sf_timing : bool := false.
Ltac2 mutable sf_check : bool := false.
Ltac2 mutable sf_stop : int := 100.
Ltac2 stop (k : int) : unit := if Int.le sf_stop k then Control.zero Not_found else ().
Ltac2 rec strip_cast (c : constr) : constr :=
  match Constr.Unsafe.kind c with Constr.Unsafe.Cast c' _ _ => strip_cast c' | _ => c end.
Ltac2 tm (s : string) (f : unit -> 'a) : 'a := if sf_timing then Control.time (Some s) f else f ().


Ltac2 kof (r : Std.reference) : constant :=
  match r with Std.ConstRef k => k | _ => sf_fail "kof" end.
Ltac2 cof (r : Std.reference) : constructor :=
  match r with Std.ConstructRef k => k | _ => sf_fail "cof" end.

Ltac2 is_k (k : constant) (c : constr) : bool :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.Constant k' _ => Constant.equal k k'
  | _ => false
  end.
Ltac2 is_c (k : constructor) (c : constr) : bool :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.Constructor k' _ => Constructor.equal k k'
  | _ => false
  end.
Ltac2 app_of_k (k : constant) (c : constr) : constr array option :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.App f args => if is_k k f then Some args else None
  | _ => None
  end.
Ltac2 app_of_c (k : constructor) (c : constr) : constr array option :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.App f args => if is_c k f then Some args else None
  | _ => None
  end.

Ltac2 is_app_of (h : constr) (c : constr) : constr array option :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.App f args => if Constr.equal f h then Some args else None
  | _ => None
  end.

Ltac2 const_k (c : constr) : constant :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.Constant k _ => k
  | _ => sf_fail "const_k"
  end.

Ltac2 rec is_pos_lit (c : constr) : bool :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.Constructor _ _ => true
  | Constr.Unsafe.App f args =>
      match Constr.Unsafe.kind f with
      | Constr.Unsafe.Constructor _ _ => if Int.equal (Array.length args) 1 then is_pos_lit (Array.get args 0) else false
      | _ => false
      end
  | _ => false
  end.
Ltac2 is_zlit (c : constr) : bool :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.Constructor _ _ => true
  | Constr.Unsafe.App f args =>
      match Constr.Unsafe.kind f with
      | Constr.Unsafe.Constructor _ _ => if Int.equal (Array.length args) 1 then is_pos_lit (sf_get args 0) else false
      | _ => false
      end
  | _ => false
  end.

Ltac2 is_concrete_map (r : constr) : bool :=
  match Constr.Unsafe.kind r with
  | Constr.Unsafe.App f args =>
      if Constr.equal f '@TNode then true
      else if Constr.equal f '@mkR then Int.equal (Array.length args) 31
      else false
  | Constr.Unsafe.Constructor _ _ => false
  | _ => false
  end ||
  (match Constr.Unsafe.kind r with
   | Constr.Unsafe.App f args => if Constr.equal f '@TEmpty then Int.equal (Array.length args) 1 else false
   | _ => false
   end).

Ltac2 rec map_closed (f : constr -> constr option) (c : constr) : constr :=
  match f c with
  | Some c' => c'
  | None => Constr.Unsafe.map (map_closed f) c
  end.

Ltac2 is_lit_app (cbv_ : constructor) (c : constr) : bool :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.App f args =>
      match Constr.Unsafe.kind f with
      | Constr.Unsafe.Constructor k _ => if Constructor.equal k cbv_ then true else is_pos_lit c
      | _ => false
      end
  | Constr.Unsafe.Constructor _ _ => true
  | _ => false
  end.

Ltac2 rec map_closed_nolit (cbv_ : constructor) (f : constr -> constr option) (c : constr) : constr :=
  if is_lit_app cbv_ c then c else
  match f c with
  | Some c' => c'
  | None => Constr.Unsafe.map (map_closed_nolit cbv_ f) c
  end.

Ltac2 rec pos_int (c : constr) : int :=
  lazy_match! c with
  | xH => 1
  | xO ?p => Int.mul 2 (pos_int p)
  | xI ?p => Int.add 1 (Int.mul 2 (pos_int p))
  end.
Ltac2 reg_int (r : constr) : int option :=
  match Constr.Unsafe.kind r with
  | Constr.Unsafe.App f args =>
      if Int.equal (Array.length args) 3 then
        let z := sf_get args 1 in
        if Constr.equal z 'Z0 then Some 0 else
        lazy_match! z with
        | Zpos ?p => Some (pos_int p)
        | _ => None
        end
      else None
  | _ => None
  end.

Ltac2 zlit_int (c : constr) : int option :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.Constructor _ _ => Some 0
  | Constr.Unsafe.App f args =>
      if Int.equal (Array.length args) 1 then
        match Constr.Unsafe.kind f with
        | Constr.Unsafe.Constructor k _ =>
            if Constructor.equal k (cof reference:(Zpos)) then Some (pos_int (Array.get args 0))
            else if Constructor.equal k (cof reference:(Zneg)) then Some (Int.sub 0 (pos_int (Array.get args 0)))
            else None
        | _ => None
        end
      else None
  | _ => None
  end.
Ltac2 rec pos_of_int (n : int) : constr :=
  if Int.le n 1 then Env.instantiate reference:(xH)
  else if Int.equal (Int.mod n 2) 0 then Constr.Unsafe.make (Constr.Unsafe.App (Env.instantiate reference:(xO)) [| pos_of_int (Int.div n 2) |])
  else Constr.Unsafe.make (Constr.Unsafe.App (Env.instantiate reference:(xI)) [| pos_of_int (Int.div n 2) |]).
Ltac2 int_zlit (n : int) : constr :=
  if Int.equal n 0 then Env.instantiate reference:(Z0)
  else if Int.lt 0 n then Constr.Unsafe.make (Constr.Unsafe.App (Env.instantiate reference:(Zpos)) [| pos_of_int n |])
  else Constr.Unsafe.make (Constr.Unsafe.App (Env.instantiate reference:(Zneg)) [| pos_of_int (Int.sub 0 n) |]).
Ltac2 nlit_int (c : constr) : int option :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.Constructor _ _ => Some 0
  | Constr.Unsafe.App _ args => if Int.equal (Array.length args) 1 then Some (pos_int (Array.get args 0)) else None
  | _ => None
  end.
Ltac2 rec ipow2 (k : int) : int := if Int.le k 0 then 1 else Int.mul 2 (ipow2 (Int.sub k 1)).
Ltac2 imm_signed (imm : constr) : int option :=
  match Constr.Unsafe.kind imm with
  | Constr.Unsafe.App _ args =>
      if Int.equal (Array.length args) 3 then
        match nlit_int (Array.get args 0), zlit_int (Array.get args 1) with
        | Some n, Some z =>
            if Int.le n 32 then
              (if Int.le 1 n then
                 (if Int.lt z (ipow2 (Int.sub n 1)) then Some z else Some (Int.sub z (ipow2 n)))
               else None)
            else None
        | _, _ => None
        end
      else None
  | _ => None
  end.

Ltac2 x0_sub (kx0 : constant) (c : constr) : constr option :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.App f args =>
      if is_k kx0 f then
        match reg_int (sf_get args 0) with
        | Some n => if Int.equal n 0 then Some 'true else Some 'false
        | None =>
            let r := sf_get args 0 in
            if Constr.Unsafe.is_closed r then Some (eval vm_compute in (is_x0 $r)) else None
        end
      else None
  | _ => None
  end.

Ltac2 exec_abs (sz : constr) (i : constr) (f : constr) (pc : constr) (fc : constr) (rv : constr) : constr :=
  let t0 := Constr.Unsafe.make (Constr.Unsafe.App (Env.instantiate reference:(sf_exec_abs)) [| sz; i |]) in
  let t := eval cbv beta iota zeta delta [sf_exec_abs exec with_pc with_regs with_fregs with_fcsr with_resv
     rget rset fget fset c_regs c_fregs c_pc c_fcsr c_resv load_val store_val branch_taken inval_resv
     width_bytes accrue fari_d fcmp_d fari_s fcmp_s is_x0 bv_unsigned Z.eqb] in $t0 in
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.Lambda b1 t1 =>
      match Constr.Unsafe.kind t1 with
      | Constr.Unsafe.Lambda _ t2 =>
          match Constr.Unsafe.kind t2 with
          | Constr.Unsafe.Lambda _ t3 =>
              match Constr.Unsafe.kind t3 with
              | Constr.Unsafe.Lambda _ t4 =>
                  match Constr.Unsafe.kind t4 with
                  | Constr.Unsafe.Lambda _ body =>
                      let body := Constr.Unsafe.substnl [rv; fc; '(Z_to_bv 64 $pc); f] 0 body in
                      let lam := Constr.Unsafe.make (Constr.Unsafe.Lambda b1 body) in
                      let lam := eval cbv beta iota in $lam in
                      match Constr.Unsafe.kind lam with
                      | Constr.Unsafe.Lambda _ body => body
                      | _ => sf_fail "exec_abs"
                      end
                  | _ => sf_fail "exec_abs"
                  end
              | _ => sf_fail "exec_abs"
              end
          | _ => sf_fail "exec_abs"
          end
      | _ => sf_fail "exec_abs"
      end
  | _ => sf_fail "exec_abs"
  end.

Ltac2 rec pos_path (p : constr) : bool list :=
  lazy_match! p with
  | xH => []
  | xO ?q => false :: pos_path q
  | xI ?q => true :: pos_path q
  end.

Ltac2 rec tree_get (path : bool list) (t : constr) : constr :=
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.App h args =>
      if Int.equal (Array.length args) 4 then
        match path with
        | [] => lazy_match! (sf_get args 2) with Some ?v => v | _ => sf_fail "tree_get: empty leaf" end
        | d :: path' => if d then tree_get path' (sf_get args 3) else tree_get path' (sf_get args 1)
        end
      else sf_fail "tree_get: TEmpty"
  | _ => sf_fail "tree_get: not a tree"
  end.

Ltac2 rec tree_set_ (csome : constr) (path : bool list) (v : constr) (t : constr) : constr :=
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.App h args =>
      if Int.equal (Array.length args) 4 then
        match path with
        | [] =>
            let ty := sf_get args 0 in
            Constr.Unsafe.make (Constr.Unsafe.App h [| ty; sf_get args 1; Constr.Unsafe.make (Constr.Unsafe.App csome [| ty; v |]); sf_get args 3 |])
        | d :: path' =>
            if d then Constr.Unsafe.make (Constr.Unsafe.App h [| sf_get args 0; sf_get args 1; sf_get args 2; tree_set_ csome path' v (sf_get args 3) |])
            else Constr.Unsafe.make (Constr.Unsafe.App h [| sf_get args 0; tree_set_ csome path' v (sf_get args 1); sf_get args 2; sf_get args 3 |])
        end
      else sf_fail "tree_set: TEmpty"
  | _ => sf_fail "tree_set: not a tree"
  end.

Ltac2 tree_set (path : bool list) (v : constr) (t : constr) : constr := tree_set_ '@Some path v t.

Ltac2 rec tree_leaves (t : constr) : constr list :=
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.App h args =>
      if Int.equal (Array.length args) 4 then
        let vs := match Constr.Unsafe.kind (sf_get args 2) with
                  | Constr.Unsafe.App _ sargs => if Int.equal (Array.length sargs) 2 then [sf_get sargs 1] else []
                  | _ => []
                  end in
        List.append (tree_leaves (sf_get args 1)) (List.append vs (tree_leaves (sf_get args 3)))
      else []
  | _ => []
  end.

Ltac2 rec int_path (p : int) : bool list :=
  if Int.le p 1 then [] else
  let b := Int.equal (Int.mod p 2) 1 in b :: int_path (Int.div p 2).
Ltac2 key_path (k : constr) : bool list :=
  match reg_int k with
  | Some n => int_path (Int.add n 1)
  | None => let p := eval vm_compute in (bv_key $k) in pos_path p
  end.

Ltac2 is_c_app (f : constr) : bool :=
  match Constr.Unsafe.kind f with
  | Constr.Unsafe.Constructor k _ =>
      if Constructor.equal k (cof reference:(BV)) then true
      else if Constructor.equal k (cof reference:(Zpos)) then true
      else if Constructor.equal k (cof reference:(Zneg)) then true
      else if Constructor.equal k (cof reference:(Npos)) then true
      else false
  | _ => false
  end.

Ltac2 rec resolve (kget : constant) (kset : constant) (ru : constr) (d : int) (c : constr) (hit : bool ref) : constr :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.App f args =>
      if is_c_app f then c else
      let args := Array.map (fun a => resolve kget kset ru d a hit) args in
      if is_k kget f then
        match Constr.Unsafe.kind (sf_get args 0) with
        | Constr.Unsafe.Rel n =>
            if Int.equal n (Int.add 1 d) then
              (hit.(contents) := true; tree_get (key_path (sf_get args 1)) ru)
            else Constr.Unsafe.make (Constr.Unsafe.App f args)
        | _ => Constr.Unsafe.make (Constr.Unsafe.App f args)
        end
      else if is_k kset f then
        if Int.equal (Array.length args) 5 then
          match Constr.Unsafe.kind (sf_get args 4) with
          | Constr.Unsafe.Rel n =>
              if Int.equal n (Int.add 1 d) then
                if Int.equal d 0 then
                  (hit.(contents) := true; tree_set (key_path (sf_get args 2)) (sf_get args 3) ru)
                else Constr.Unsafe.make (Constr.Unsafe.App f args)
              else Constr.Unsafe.make (Constr.Unsafe.App f args)
          | _ => Constr.Unsafe.make (Constr.Unsafe.App f args)
          end
        else Constr.Unsafe.make (Constr.Unsafe.App f args)
      else Constr.Unsafe.make (Constr.Unsafe.App (resolve kget kset ru d f hit) args)
  | Constr.Unsafe.Lambda b body => Constr.Unsafe.make (Constr.Unsafe.Lambda b (resolve kget kset ru (Int.add d 1) body hit))
  | Constr.Unsafe.Case ci ret iv scr brs =>
      Constr.Unsafe.make (Constr.Unsafe.Case ci ret iv (resolve kget kset ru d scr hit) (Array.map (fun br => resolve kget kset ru d br hit) brs))
  | _ => c
  end.


Ltac2 const_set (l : Std.reference list) : constant FSet.t :=
  List.fold_left (fun s r => match r with Std.ConstRef k => FSet.add k s | _ => s end)
    (FSet.empty FSet.Tags.constant_tag) l.

Ltac2 bad_consts () : constant FSet.t := const_set [
  reference:(lift_result); reference:(interp_eff0); reference:(exec); reference:(with_pc); 
  reference:(with_regs); reference:(with_fregs); reference:(with_fcsr); reference:(with_resv); 
  reference:(rget); reference:(rset); reference:(fget); reference:(fset); reference:(c_regs); 
  reference:(c_fregs); reference:(c_pc); reference:(c_fcsr); reference:(c_resv); reference:(MS_of_core); 
  reference:(load_val); reference:(store_val); reference:(branch_taken); reference:(inval_resv); 
  reference:(width_bytes); reference:(accrue); reference:(fari_d); reference:(fcmp_d); reference:(fari_s); 
  reference:(fcmp_s); reference:(is_x0); reference:(reg_get); reference:(tget); reference:(tset); 
  reference:(cbytes); reference:(alu64); reference:(alu32); reference:(mul_div); 
  
  
  reference:(Z_to_le_bytes); reference:(v_addi); reference:(v_add); reference:(v_sub); reference:(v_mul); 
  reference:(v_andi); reference:(v_ori); reference:(v_xori); reference:(v_and); reference:(v_or); 
  reference:(v_xor); reference:(v_slli); reference:(v_srli); reference:(v_srai); reference:(v_sll); 
  reference:(v_srl); reference:(v_sra); reference:(v_lui); reference:(v_auipc); reference:(v_addiw); 
  reference:(v_slliw); reference:(v_srliw); reference:(v_sraiw); reference:(v_addw); reference:(v_subw); 
  reference:(v_sllw); reference:(v_srlw); reference:(v_sraw); reference:(v_mulh); reference:(v_mulhsu); 
  reference:(v_mulhu); reference:(v_mulw); reference:(btgt); reference:(w0); reference:(w1) ].

Ltac2 bad_consts_z () : constant FSet.t := const_set [
  reference:(zxb); reference:(v_sltu); reference:(v_slt); reference:(v_sltiu); reference:(v_slti) ].

Ltac2 inert_heads () : constant FSet.t := const_set [
  reference:(Z.add); reference:(Z.sub); reference:(Z.mul); reference:(Z.opp); reference:(Z.land); reference:(Z.lor);
  reference:(Z.lxor); reference:(Z.shiftl); reference:(Z.shiftr); reference:(Z.b2z); reference:(Z.of_nat); reference:(Z.pow);
  reference:(Z.div); reference:(Z.quot); reference:(Z.rem); reference:(Z.abs); reference:(Z.min); reference:(Z.max);
  reference:(bv_signed); reference:(bv_swrap); reference:(Z.to_nat); reference:(Z.sgn); reference:(Z.ones); reference:(Z.lnot) ].
Ltac2 sp_consts () : constant FSet.t := const_set [
  reference:(Z.add); reference:(Z.sub); reference:(Z.mul); reference:(Z.shiftl); reference:(Z.shiftr);
  reference:(Z.land); reference:(Z.lor); reference:(Z.lxor); reference:(Z.modulo); reference:(Z.pow);
  reference:(bv_unsigned); reference:(bv_signed); reference:(bv_wrap); reference:(bv_swrap); reference:(Z_to_bv);
  reference:(ret_pc); reference:(low32); reference:(nan_box); reference:(bv_add); reference:(bv_and);
  reference:(sext); reference:(zext); reference:(bvmap_set); reference:(bv_extract) ].
Ltac2 Type sf_ctx := {
  bc : constant FSet.t;  bcz : constant FSet.t;  zm : bool;
  k_zadd : constant; k_zsub : constant; k_zmul : constant; k_zshl : constant; k_zshr : constant; k_zland : constant;
  k_zlor : constant; k_zlxor : constant; k_zmod : constant; k_zpow : constant;
  k_unsigned : constant; k_signed : constant; k_wrap : constant; k_swrap : constant; k_ztobv : constant; k_retpc : constant;
  k_concat : constant; k_extract : constant; k_sext : constant; k_zext : constant; k_low32 : constant; k_nanbox : constant;
  k_lebw : constant; k_le8 : constant; k_le4 : constant; k_le2 : constant; k_le1 : constant;
  k_bvset : constant; k_mkr : constant; c_tnode : constructor; c_tempty : constructor;
  k_bvadd : constant; k_bvand : constant; k_bvnot : constant;
  c_z0 : constructor; c_cons : constructor; c_n64 : constr; c_n32 : constr;
  c_zpos : constructor;
  sp_k : constant FSet.t;
  idioms_seen : bool ref;
  uz_seen : bool ref;
  inert : constant FSet.t;
  qmode : bool ref;
  lit_delta : bool ref
}.

Ltac2 mk_ctx (z : bool) : sf_ctx := {
  bc := bad_consts (); bcz := bad_consts_z (); zm := z;
  k_zadd := kof reference:(Z.add); k_zsub := kof reference:(Z.sub); k_zmul := kof reference:(Z.mul);
  k_zshl := kof reference:(Z.shiftl); k_zshr := kof reference:(Z.shiftr);
  k_zland := kof reference:(Z.land); k_zlor := kof reference:(Z.lor); k_zlxor := kof reference:(Z.lxor);
  k_zmod := kof reference:(Z.modulo); k_zpow := kof reference:(Z.pow);
  k_unsigned := kof reference:(bv_unsigned); k_signed := kof reference:(bv_signed); k_wrap := kof reference:(bv_wrap);
  k_swrap := kof reference:(bv_swrap); k_ztobv := kof reference:(Z_to_bv); k_retpc := kof reference:(ret_pc);
  k_concat := kof reference:(bv_concat); k_extract := kof reference:(bv_extract); k_sext := kof reference:(sext);
  k_zext := kof reference:(zext); k_low32 := kof reference:(low32); k_nanbox := kof reference:(nan_box);
  k_lebw := kof reference:(le_bytes_to_word); k_le8 := kof reference:(le8); k_le4 := kof reference:(le4);
  k_le2 := kof reference:(le2); k_le1 := kof reference:(le1);
  k_bvset := kof reference:(bvmap_set); k_mkr := kof reference:(mkR);
  c_tnode := cof reference:(TNode); c_tempty := cof reference:(TEmpty);
  k_bvadd := kof reference:(bv_add); k_bvand := kof reference:(bv_and); k_bvnot := kof reference:(bv_not);
  c_z0 := cof reference:(Z0); c_cons := cof reference:(cons); c_n64 := '(64%N); c_n32 := '(32%N);
  c_zpos := cof reference:(Zpos); sp_k := sp_consts ();
  idioms_seen := { contents := false }; uz_seen := { contents := false }; inert := inert_heads ();
  qmode := { contents := false }; lit_delta := { contents := false } }.

Ltac2 ctx_mode (x : sf_ctx) (z : bool) : sf_ctx := {
  bc := x.(bc); bcz := x.(bcz); zm := z;
  k_zadd := x.(k_zadd); k_zsub := x.(k_zsub); k_zmul := x.(k_zmul); k_zshl := x.(k_zshl); k_zshr := x.(k_zshr);
  k_zland := x.(k_zland); k_zlor := x.(k_zlor); k_zlxor := x.(k_zlxor); k_zmod := x.(k_zmod); k_zpow := x.(k_zpow);
  k_unsigned := x.(k_unsigned); k_signed := x.(k_signed); k_wrap := x.(k_wrap); k_swrap := x.(k_swrap);
  k_ztobv := x.(k_ztobv); k_retpc := x.(k_retpc); k_concat := x.(k_concat); k_extract := x.(k_extract);
  k_sext := x.(k_sext); k_zext := x.(k_zext); k_low32 := x.(k_low32); k_nanbox := x.(k_nanbox);
  k_lebw := x.(k_lebw); k_le8 := x.(k_le8); k_le4 := x.(k_le4); k_le2 := x.(k_le2); k_le1 := x.(k_le1);
  k_bvset := x.(k_bvset); k_mkr := x.(k_mkr); c_tnode := x.(c_tnode); c_tempty := x.(c_tempty);
  k_bvadd := x.(k_bvadd); k_bvand := x.(k_bvand); k_bvnot := x.(k_bvnot);
  c_z0 := x.(c_z0); c_cons := x.(c_cons); c_n64 := x.(c_n64); c_n32 := x.(c_n32);
  c_zpos := x.(c_zpos); sp_k := x.(sp_k);
  idioms_seen := { contents := false }; uz_seen := { contents := false }; inert := x.(inert);
  qmode := { contents := false }; lit_delta := x.(lit_delta) }.

Ltac2 ctx_fresh (x : sf_ctx) : sf_ctx := {
  bc := x.(bc); bcz := x.(bcz); zm := x.(zm);
  k_zadd := x.(k_zadd); k_zsub := x.(k_zsub); k_zmul := x.(k_zmul); k_zshl := x.(k_zshl); k_zshr := x.(k_zshr);
  k_zland := x.(k_zland); k_zlor := x.(k_zlor); k_zlxor := x.(k_zlxor); k_zmod := x.(k_zmod); k_zpow := x.(k_zpow);
  k_unsigned := x.(k_unsigned); k_signed := x.(k_signed); k_wrap := x.(k_wrap); k_swrap := x.(k_swrap);
  k_ztobv := x.(k_ztobv); k_retpc := x.(k_retpc); k_concat := x.(k_concat); k_extract := x.(k_extract);
  k_sext := x.(k_sext); k_zext := x.(k_zext); k_low32 := x.(k_low32); k_nanbox := x.(k_nanbox);
  k_lebw := x.(k_lebw); k_le8 := x.(k_le8); k_le4 := x.(k_le4); k_le2 := x.(k_le2); k_le1 := x.(k_le1);
  k_bvset := x.(k_bvset); k_mkr := x.(k_mkr); c_tnode := x.(c_tnode); c_tempty := x.(c_tempty);
  k_bvadd := x.(k_bvadd); k_bvand := x.(k_bvand); k_bvnot := x.(k_bvnot);
  c_z0 := x.(c_z0); c_cons := x.(c_cons); c_n64 := x.(c_n64); c_n32 := x.(c_n32);
  c_zpos := x.(c_zpos); sp_k := x.(sp_k);
  idioms_seen := { contents := false }; uz_seen := { contents := false }; inert := x.(inert);
  qmode := { contents := (x.(qmode)).(contents) }; lit_delta := { contents := false } }.

Ltac2 is_constructor_app (c : constr) : bool :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.Constructor _ _ => true
  | Constr.Unsafe.App f _ => match Constr.Unsafe.kind f with Constr.Unsafe.Constructor _ _ => true | _ => false end
  | _ => false
  end.

Ltac2 head_k (k : constant) (c : constr) : bool :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.App f _ => is_k k f
  | _ => false
  end.

Ltac2 head_c (k : constructor) (c : constr) : bool :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.App f _ => is_c k f
  | _ => false
  end.

Ltac2 app_args (c : constr) : constr array :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.App _ a => a
  | _ => [| |]
  end.

Ltac2 arg_last (c : constr) : constr := let a := app_args c in sf_get a (Int.sub (Array.length a) 1).

Ltac2 both_lit (a : constr) (b : constr) : bool := if is_zlit a then is_zlit b else false.

Ltac2 rec pos_depth_ge (c : constr) (n : int) : bool :=
  if Int.le n 1 then true else
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.App _ args => if Int.equal (Array.length args) 1 then pos_depth_ge (Array.get args 0) (Int.sub n 1) else false
  | _ => false
  end.
Ltac2 zlit_ge_2_64 (x : sf_ctx) (b : constr) : bool :=
  match Constr.Unsafe.kind b with
  | Constr.Unsafe.App f args => if is_c (x.(c_zpos)) f then pos_depth_ge (sf_get args 0) 65 else false
  | _ => false
  end.

Ltac2 ztobv_lit (x : sf_ctx) (c : constr) : bool :=
  if head_k (x.(k_ztobv)) c then is_zlit (arg_last c) else false.

Ltac2 le_list_redex (x : sf_ctx) (bs : constr) : bool :=
  if head_k (x.(k_le8)) bs then true else if head_k (x.(k_le4)) bs then true
  else if head_k (x.(k_le2)) bs then true else if head_k (x.(k_le1)) bs then true
  else head_c (x.(c_cons)) bs.
Ltac2 extract_redex (x : sf_ctx) (c : constr) : bool :=
  if head_k (x.(k_extract)) c then
    (let b := arg_last c in if head_k (x.(k_lebw)) b then le_list_redex x (arg_last b) else false)
  else false.

Ltac2 suspicious (x : sf_ctx) (t : constr) : bool :=
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.Var id => match Control.hyp_value id with Some _ => true | None => false end
  | Constr.Unsafe.Constant k _ => if Constant.equal k (x.(k_ztobv)) then false else true
  | Constr.Unsafe.App f _ =>
      match Constr.Unsafe.kind f with
      | Constr.Unsafe.Constant k _ => if Constant.equal k (x.(k_ztobv)) then false else true
      | Constr.Unsafe.Var id => match Control.hyp_value id with Some _ => true | None => false end
      | _ => false
      end
  | _ => false
  end.
Ltac2 could_be_ztobv (x : sf_ctx) (t : constr) : bool := if head_k (x.(k_ztobv)) t then true else suspicious x t.
Ltac2 could_be_sext (x : sf_ctx) (t : constr) : bool := if head_k (x.(k_sext)) t then true else suspicious x t.
Ltac2 unsigned64_possible (x : sf_ctx) (u : constr) : bool :=
  let a := app_args u in
  if Int.equal (Array.length a) 2 then
    (let w := Array.get a 0 in
     if Constr.equal w (x.(c_n64)) then true
     else Bool.neg (match Constr.Unsafe.kind w with
                    | Constr.Unsafe.Constructor _ _ => true
                    | Constr.Unsafe.App f args =>
                        (match Constr.Unsafe.kind f with
                         | Constr.Unsafe.Constructor _ _ => if Int.equal (Array.length args) 1 then is_pos_lit (Array.get args 0) else false
                         | _ => false
                         end)
                    | _ => false
                    end))
  else true.
Ltac2 unsigned_ztobv (x : sf_ctx) (u : constr) : bool :=
  if head_k (x.(k_unsigned)) u then (if unsigned64_possible x u then could_be_ztobv x (arg_last u) else false) else false.

Ltac2 rec u_red_risky (x : sf_ctx) (inert : constant FSet.t) (fuel : int) (u : constr) : bool :=
  if Int.le fuel 0 then true else
  match Constr.Unsafe.kind (match Constr.Unsafe.kind u with Constr.Unsafe.App f _ => f | _ => u end) with
  | Constr.Unsafe.Constant k _ =>
      if Constant.equal k (x.(k_zmod)) then true
      else if Constant.equal k (x.(k_wrap)) then true
      else if Constant.equal k (x.(k_unsigned)) then (if unsigned64_possible x u then could_be_ztobv x (arg_last u) else false)
      else if FSet.mem k inert then false
      else
        (match Control.case (fun () => eval red in $u) with
         | Val (u', _) => if Constr.equal u u' then false else u_red_risky x inert (Int.sub fuel 1) u'
         | Err _ => false
         end)
  | Constr.Unsafe.Var id => match Control.hyp_value id with Some b => u_red_risky x inert (Int.sub fuel 1) b | None => false end
  | _ => false
  end.
Ltac2 rec b_red_unsigned (x : sf_ctx) (fuel : int) (b : constr) : bool :=
  if Int.le fuel 0 then true else
  match Constr.Unsafe.kind (match Constr.Unsafe.kind b with Constr.Unsafe.App f _ => f | _ => b end) with
  | Constr.Unsafe.Constant k _ =>
      if Constant.equal k (x.(k_unsigned)) then unsigned64_possible x b
      else if FSet.mem k (x.(inert)) then false
      else if Constant.equal k (x.(k_zmod)) then false
      else if Constant.equal k (x.(k_wrap)) then false
      else
        (match Control.case (fun () => eval red in $b) with
         | Val (b', _) => if Constr.equal b b' then false else b_red_unsigned x (Int.sub fuel 1) b'
         | Err _ => false
         end)
  | Constr.Unsafe.Var id => match Control.hyp_value id with Some v => b_red_unsigned x (Int.sub fuel 1) v | None => false end
  | _ => false
  end.

Ltac2 u_risky (x : sf_ctx) (u : constr) : bool :=
  match Constr.Unsafe.kind u with
  | Constr.Unsafe.Var id => match Control.hyp_value id with Some _ => u_red_risky x (x.(inert)) 6 u | None => false end
  | Constr.Unsafe.App _ _ => if is_zlit u then false else u_red_risky x (x.(inert)) 6 u
  | Constr.Unsafe.Constant _ _ => u_red_risky x (x.(inert)) 6 u
  | _ => false
  end.

Ltac2 rec risky (x : sf_ctx) (t : constr) : bool :=
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.App f args =>
      (match Constr.Unsafe.kind f with
       | Constr.Unsafe.Constant k _ =>
           if Constant.equal k (x.(k_ztobv)) then
             (let b := arg_last t in
              if head_k (x.(k_zadd)) b then
                (let ab := app_args b in
                 let u0 := sf_get ab 0 in let u1 := sf_get ab 1 in
                 (if head_k (x.(k_unsigned)) u0 then suspicious x (arg_last u0) else u_risky x u0) ||
                 (if head_k (x.(k_unsigned)) u1 then suspicious x (arg_last u1) else u_risky x u1))
              else false)
           else if Constant.equal k (x.(k_bvadd)) then
             (let a := sf_get args 1 in let b := sf_get args 2 in
              if could_be_ztobv x a then (if could_be_ztobv x b then (suspicious x a || suspicious x b) else false) else false)
           else false
       | _ => false
       end) ||
      Array.exist (risky x) args
  | Constr.Unsafe.Lambda _ b => risky x b
  | Constr.Unsafe.Case _ _ _ scr brs => if risky x scr then true else Array.exist (risky x) brs
  | _ => false
  end.

Ltac2 bad_app_o (x : sf_ctx) (k : constant) (args : constr array) : bool :=
  let n := Array.length args in
  if Int.equal n 2 then
    let a := sf_get args 0 in let b := sf_get args 1 in
    if Constant.equal k (x.(k_zadd)) then
      (if is_zlit b then (if is_zlit a then true else (if head_k (x.(k_zadd)) a then is_zlit (sf_get (app_args a) 1) else false))
       else false)
    else if Constant.equal k (x.(k_zsub)) then both_lit a b
    else if Constant.equal k (x.(k_zmul)) then both_lit a b
    else if Constant.equal k (x.(k_zshl)) then both_lit a b
    else if Constant.equal k (x.(k_zshr)) then
      ((x.(idioms_seen)).(contents) := true; both_lit a b)
    else if Constant.equal k (x.(k_zland)) then both_lit a b
    else if Constant.equal k (x.(k_zlor)) then both_lit a b
    else if Constant.equal k (x.(k_zlxor)) then both_lit a b
    else if Constant.equal k (x.(k_zmod)) then
      ((x.(idioms_seen)).(contents) := true; (if x.(zm) then both_lit a b else false))
    else if Constant.equal k (x.(k_zpow)) then (if x.(zm) then both_lit a b else false)
    else if Constant.equal k (x.(k_unsigned)) then
      ((if head_k (x.(k_ztobv)) b then (if Constr.equal (sf_get (app_args b) 0) (x.(c_n64)) then (x.(uz_seen)).(contents) := true else ()) else ());
       if is_constructor_app b then true
       else if head_k (x.(k_concat)) b then true
       else if head_k (x.(k_ztobv)) b then (if x.(zm) then true else is_zlit (arg_last b))
       else false)
    else if Constant.equal k (x.(k_signed)) then
      (if is_constructor_app b then true
       else if head_k (x.(k_concat)) b then true
       else ztobv_lit x b)
    else if Constant.equal k (x.(k_wrap)) then is_zlit b
    else if Constant.equal k (x.(k_swrap)) then is_zlit b
    else if Constant.equal k (x.(k_ztobv)) then
      (if Constr.equal a (x.(c_n64)) then
        (if head_k (x.(k_zadd)) b then
           (let ab := app_args b in
            if is_c (x.(c_z0)) (sf_get ab 1) then true
            else if unsigned_ztobv x (sf_get ab 0) then true
            else if unsigned_ztobv x (sf_get ab 1) then true
            else if u_risky x (sf_get ab 0) then true
            else u_risky x (sf_get ab 1))
         else if head_k (x.(k_unsigned)) b then Constr.equal (sf_get (app_args b) 0) (x.(c_n64))
         else if (match Constr.Unsafe.kind b with
                  | Constr.Unsafe.App f _ => (match Constr.Unsafe.kind f with Constr.Unsafe.Constant _ _ => true | Constr.Unsafe.Var _ => true | _ => false end)
                  | Constr.Unsafe.Var _ => true | Constr.Unsafe.Constant _ _ => true | _ => false end)
              then (if is_zlit b then false
                    else if (x.(qmode)).(contents) then
                      ((if b_red_unsigned x 6 b then (x.(lit_delta)).(contents) := true else ()); false)
                    else b_red_unsigned x 6 b)
         else if x.(zm) then
           (if head_k (x.(k_zmod)) b then true
            else if is_zlit b then (lazy_match! (eval vm_compute in (Z.leb 18446744073709551616 $b)) with true => true | _ => false end)
            else false)
         else false)
       else false)
    else false
  else if Int.equal n 1 then
    let a := sf_get args 0 in
    if Constant.equal k (x.(k_retpc)) then ztobv_lit x a
    else if Constant.equal k (x.(k_low32)) then ztobv_lit x a
    else if Constant.equal k (x.(k_nanbox)) then ztobv_lit x a
    else false
  else if Int.equal n 3 then
    if Constant.equal k (x.(k_bvadd)) then
      (let a := sf_get args 1 in let b := sf_get args 2 in
       if could_be_sext x b then true
       else if could_be_ztobv x a then could_be_ztobv x b else false)
    else if Constant.equal k (x.(k_bvand)) then
      head_k (x.(k_bvnot)) (sf_get args 2)
    else if Constant.equal k (x.(k_sext)) then
      (let b := sf_get args 2 in
       if ztobv_lit x b then true else if head_k (x.(k_concat)) b then true else extract_redex x b)
    else if Constant.equal k (x.(k_zext)) then
      (let b := sf_get args 2 in if ztobv_lit x b then true else extract_redex x b)
    else false
  else if Int.equal n 5 then
    (if Constant.equal k (x.(k_bvset)) then
       (let base := sf_get args 4 in
        if head_c (x.(c_tnode)) base then true
        else if head_c (x.(c_tempty)) base then true
        else if head_k (x.(k_mkr)) base then true
        else if head_k (x.(k_bvset)) base then
          (match reg_int (sf_get args 2), reg_int (sf_get (app_args base) 2) with
           | Some a, Some b => Int.ge a b
           | _, _ => true
           end)
        else false)
     else false)
  else if Int.equal n 4 then
    (if Constant.equal k (x.(k_extract)) then
      (let b := sf_get args 3 in if head_k (x.(k_lebw)) b then le_list_redex x (arg_last b) else false)
     else false)
  else false.

Ltac2 rec bad_o (x : sf_ctx) (c : constr) : bool :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.App f args =>
      match Constr.Unsafe.kind f with
      | Constr.Unsafe.Constant k _ =>
          if FSet.mem k (x.(bc)) then true
          else if (if x.(zm) then FSet.mem k (x.(bcz)) else false) then true
          else if bad_app_o x k args then true
          else bad_args_o x args 0 (Array.length args)
      | Constr.Unsafe.Constructor _ _ => bad_args_o x args 0 (Array.length args)
      | Constr.Unsafe.Lambda _ _ => true
      | _ => if bad_o x f then true else bad_args_o x args 0 (Array.length args)
      end
  | Constr.Unsafe.Constant k _ =>
      if FSet.mem k (x.(bc)) then true else (if x.(zm) then FSet.mem k (x.(bcz)) else false)
  | Constr.Unsafe.Lambda _ body => bad_o x body
  | Constr.Unsafe.LetIn _ _ _ => true
  | Constr.Unsafe.Case _ _ _ scr brs =>
      if is_constructor_app scr then true
      else if bad_o x scr then true else bad_args_o x brs 0 (Array.length brs)
  | Constr.Unsafe.Fix _ _ _ _ => true
  | Constr.Unsafe.CoFix _ _ _ => true
  | Constr.Unsafe.Proj _ _ _ => true
  | Constr.Unsafe.Evar _ _ => true
  | Constr.Unsafe.Cast c' _ _ => bad_o x c'
  | _ => false
  end
with bad_args_o x args i n :=
  if Int.equal i n then false
  else if bad_o x (sf_get args i) then true
  else bad_args_o x args (Int.add i 1) n.


Ltac2 bad_app (x : sf_ctx) (k : constant) (args : constr array) : bool :=
  let n := Array.length args in
  if Int.equal n 2 then
    let a := sf_get args 0 in let b := sf_get args 1 in
    if Constant.equal k (x.(k_ztobv)) then
      (if Constr.equal a (x.(c_n64)) then
        (if head_k (x.(k_zadd)) b then
           (let ab := app_args b in
            if is_c (x.(c_z0)) (sf_get ab 1) then true
            else if unsigned_ztobv x (sf_get ab 0) then true
            else if unsigned_ztobv x (sf_get ab 1) then true
            else if u_risky x (sf_get ab 0) then true
            else u_risky x (sf_get ab 1))
         else if head_k (x.(k_unsigned)) b then Constr.equal (sf_get (app_args b) 0) (x.(c_n64))
         else if (match Constr.Unsafe.kind b with
                  | Constr.Unsafe.App f _ => (match Constr.Unsafe.kind f with Constr.Unsafe.Constant _ _ => true | Constr.Unsafe.Var _ => true | _ => false end)
                  | Constr.Unsafe.Var _ => true | Constr.Unsafe.Constant _ _ => true | _ => false end)
              then (if is_zlit b then false
                    else if (x.(qmode)).(contents) then
                      ((if b_red_unsigned x 6 b then (x.(lit_delta)).(contents) := true else ()); false)
                    else b_red_unsigned x 6 b)
         else if x.(zm) then
           (if head_k (x.(k_zmod)) b then true
            else if is_zlit b then zlit_ge_2_64 x b
            else false)
         else false)
       else false)
    else if Constant.equal k (x.(k_unsigned)) then
      ((if head_k (x.(k_ztobv)) b then (if Constr.equal (sf_get (app_args b) 0) (x.(c_n64)) then (x.(uz_seen)).(contents) := true else ()) else ());
       if is_constructor_app b then true
       else if head_k (x.(k_concat)) b then true
       else if head_k (x.(k_ztobv)) b then (if x.(zm) then true else is_zlit (arg_last b))
       else false)
    else if Constant.equal k (x.(k_zadd)) then
      (if is_zlit b then (if is_zlit a then true else (if head_k (x.(k_zadd)) a then is_zlit (sf_get (app_args a) 1) else false))
       else false)
    else if Constant.equal k (x.(k_zsub)) then both_lit a b
    else if Constant.equal k (x.(k_zmul)) then both_lit a b
    else if Constant.equal k (x.(k_zshl)) then both_lit a b
    else if Constant.equal k (x.(k_zshr)) then
      ((x.(idioms_seen)).(contents) := true; both_lit a b)
    else if Constant.equal k (x.(k_zland)) then both_lit a b
    else if Constant.equal k (x.(k_zlor)) then both_lit a b
    else if Constant.equal k (x.(k_zlxor)) then both_lit a b
    else if Constant.equal k (x.(k_zmod)) then
      ((x.(idioms_seen)).(contents) := true; (if x.(zm) then both_lit a b else false))
    else if Constant.equal k (x.(k_zpow)) then (if x.(zm) then both_lit a b else false)
    else if Constant.equal k (x.(k_signed)) then
      (if is_constructor_app b then true
       else if head_k (x.(k_concat)) b then true
       else ztobv_lit x b)
    else if Constant.equal k (x.(k_wrap)) then is_zlit b
    else if Constant.equal k (x.(k_swrap)) then is_zlit b
    else false
  else if Int.equal n 1 then
    let a := sf_get args 0 in
    if Constant.equal k (x.(k_retpc)) then ztobv_lit x a
    else if Constant.equal k (x.(k_low32)) then ztobv_lit x a
    else if Constant.equal k (x.(k_nanbox)) then ztobv_lit x a
    else false
  else if Int.equal n 3 then
    if Constant.equal k (x.(k_bvadd)) then
      (let a := sf_get args 1 in let b := sf_get args 2 in
       if could_be_sext x b then true
       else if could_be_ztobv x a then could_be_ztobv x b else false)
    else if Constant.equal k (x.(k_bvand)) then
      head_k (x.(k_bvnot)) (sf_get args 2)
    else if Constant.equal k (x.(k_sext)) then
      (let b := sf_get args 2 in
       if ztobv_lit x b then true else if head_k (x.(k_concat)) b then true else extract_redex x b)
    else if Constant.equal k (x.(k_zext)) then
      (let b := sf_get args 2 in if ztobv_lit x b then true else extract_redex x b)
    else false
  else if Int.equal n 5 then
    (if Constant.equal k (x.(k_bvset)) then
       (let base := sf_get args 4 in
        if head_c (x.(c_tnode)) base then true
        else if head_c (x.(c_tempty)) base then true
        else if head_k (x.(k_mkr)) base then true
        else if head_k (x.(k_bvset)) base then
          (match reg_int (sf_get args 2), reg_int (sf_get (app_args base) 2) with
           | Some a, Some b => Int.ge a b
           | _, _ => true
           end)
        else false)
     else false)
  else if Int.equal n 4 then
    (if Constant.equal k (x.(k_extract)) then
      (let b := sf_get args 3 in if head_k (x.(k_lebw)) b then le_list_redex x (arg_last b) else false)
     else false)
  else false.

Ltac2 rec lit_chain (c : constr) : bool :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.Constructor _ _ => true
  | Constr.Unsafe.App f a =>
      match Constr.Unsafe.kind f with
      | Constr.Unsafe.Constructor _ _ => if Int.equal (Array.length a) 1 then lit_chain (Array.get a 0) else false
      | _ => false
      end
  | _ => false
  end.
Ltac2 rec bad_n (x : sf_ctx) (c : constr) : bool :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.App f args =>
      match Constr.Unsafe.kind f with
      | Constr.Unsafe.Constant k _ =>
          if FSet.mem k (x.(bc)) then true
          else if (if x.(zm) then FSet.mem k (x.(bcz)) else false) then true
          else if (if FSet.mem k (x.(sp_k)) then bad_app x k args else false) then true
          else bad_args_n x args 0 (Array.length args)
      | Constr.Unsafe.Constructor _ _ =>
          if Int.equal (Array.length args) 1 then (if lit_chain (Array.get args 0) then false else bad_n x (Array.get args 0))
          else bad_args_n x args 0 (Array.length args)
      | Constr.Unsafe.Lambda _ _ => true
      | _ => if bad_n x f then true else bad_args_n x args 0 (Array.length args)
      end
  | Constr.Unsafe.Constant k _ =>
      if FSet.mem k (x.(bc)) then true else (if x.(zm) then FSet.mem k (x.(bcz)) else false)
  | Constr.Unsafe.Lambda _ body => bad_n x body
  | Constr.Unsafe.LetIn _ _ _ => true
  | Constr.Unsafe.Case _ _ _ scr brs =>
      if is_constructor_app scr then true
      else if bad_n x scr then true else bad_args_n x brs 0 (Array.length brs)
  | Constr.Unsafe.Fix _ _ _ _ => true
  | Constr.Unsafe.CoFix _ _ _ => true
  | Constr.Unsafe.Proj _ _ _ => true
  | Constr.Unsafe.Evar _ _ => true
  | Constr.Unsafe.Cast c' _ _ => bad_n x c'
  | _ => false
  end
with bad_args_n x args i n :=
  if Int.equal i n then false
  else if bad_n x (sf_get args i) then true
  else bad_args_n x args (Int.add i 1) n.



Ltac2 mutable sf_badchk : bool := false.
Ltac2 bad (x : sf_ctx) (c : constr) : bool :=
  if sf_badchk then
    (let xo := ctx_fresh x in let xn := ctx_fresh x in
     let ro := bad_o xo c in let rn := bad_n xn c in
     (if (if Bool.equal ro rn then
            (if Bool.equal ((xo.(idioms_seen)).(contents)) ((xn.(idioms_seen)).(contents)) then
               (if Bool.equal ((xo.(uz_seen)).(contents)) ((xn.(uz_seen)).(contents)) then
                  Bool.equal ((xo.(lit_delta)).(contents)) ((xn.(lit_delta)).(contents)) else false) else false) else false)
      then () else printf "BADCHK-MISMATCH %t" c);
     (if (xn.(idioms_seen)).(contents) then (x.(idioms_seen)).(contents) := true else ());
     (if (xn.(uz_seen)).(contents) then (x.(uz_seen)).(contents) := true else ());
     (if (xn.(lit_delta)).(contents) then (x.(lit_delta)).(contents) := true else ());
     rn)
  else bad_n x c.

Ltac2 rec has_litself (x : sf_ctx) (c : constr) : bool :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.App f args =>
      (if is_k (x.(k_ztobv)) f then
         (if Int.equal (Array.length args) 2 then
            (if Constr.equal (Array.get args 0) (x.(c_n64)) then
               (let b := Array.get args 1 in
                if head_k (x.(k_unsigned)) b then Constr.equal (sf_get (app_args b) 0) (x.(c_n64)) else false)
             else false)
          else false)
       else false) || (if has_litself x f then true else Array.exist (has_litself x) args)
  | Constr.Unsafe.Lambda b body => if has_litself x (Constr.Binder.type b) then true else has_litself x body
  | Constr.Unsafe.Prod b body => if has_litself x (Constr.Binder.type b) then true else has_litself x body
  | Constr.Unsafe.LetIn b v body => if has_litself x v then true else has_litself x body
  | Constr.Unsafe.Case _ _ _ scr brs => if has_litself x scr then true else Array.exist (has_litself x) brs
  | Constr.Unsafe.Cast c' _ _ => has_litself x c'
  | _ => false
  end.

Ltac2 rec bad_culprit (x : sf_ctx) (c : constr) : constr :=
  let ch := { contents := None } in
  (match Constr.Unsafe.kind c with
   | Constr.Unsafe.App f args => Array.iter (fun a => match ch.(contents) with None => if bad x a then ch.(contents) := Some a else () | Some _ => () end) args
   | Constr.Unsafe.Lambda _ b => if bad x b then ch.(contents) := Some b else ()
   | Constr.Unsafe.Case _ _ _ scr brs => if bad x scr then ch.(contents) := Some scr else Array.iter (fun a => match ch.(contents) with None => if bad x a then ch.(contents) := Some a else () | Some _ => () end) brs
   | _ => ()
   end);
  match ch.(contents) with Some a => bad_culprit x a | None => c end.

Ltac sf_probe_idioms t := assert (SF_probe t) by (progress zs_idioms; exact I).
Ltac2 idioms_hit (t : constr) : bool :=
  match Control.case (fun () => let tv := Ltac1.of_constr t in ltac1:(tv |- sf_probe_idioms tv) tv; Control.zero Not_found) with
  | Val _ => true
  | Err e => match e with Not_found => true | _ => false end
  end.

Ltac2 rest_ok (z : bool) (l : constr list) : bool :=
  let x := tm "mk_ctx" (fun () => mk_ctx z) in
  if tm "bad" (fun () => List.exist (fun t => if bad x t then (if sf_debug then printf "STEPFAST-BADREST: %t" t else ()); true else false) l) then false
  else if z then
    (if (x.(idioms_seen)).(contents) then
       (if tm "idioms" (fun () => idioms_hit (List.fold_left (fun acc t => '(($acc, $t))) 'tt l)) then false else true)
     else true)
  else true.

Ltac2 uz_safe_heads () : constant FSet.t := const_set [
  reference:(Z.add); reference:(Z.sub); reference:(Z.mul); reference:(Z.opp); reference:(Z.land); reference:(Z.lor);
  reference:(Z.lxor); reference:(Z.shiftl); reference:(Z.shiftr); reference:(Z.modulo); reference:(Z.div); reference:(Z.quot);
  reference:(Z.rem); reference:(Z.pow); reference:(Z.b2z); reference:(Z.of_nat); reference:(Z.abs); reference:(Z.min);
  reference:(Z.max); reference:(Z.eqb); reference:(Z.ltb); reference:(Z.leb); reference:(negb); reference:(andb); reference:(orb);
  reference:(Z_to_le_bytes); reference:(bv_wrap); reference:(bv_swrap); reference:(Z.to_nat); reference:(Z.sgn);
  reference:(Z.ones); reference:(Z.lnot); reference:(Z.of_N) ].
Ltac2 uz_wsafe_heads () : constant FSet.t := const_set [
  reference:(bv_unsigned); reference:(bv_signed); reference:(Lib.Mem.le8); reference:(Lib.Mem.le4);
  reference:(Lib.Mem.le2); reference:(Lib.Mem.le1) ].

Ltac2 rec uz_red_sum (x : sf_ctx) (safe : constant FSet.t) (rgt : bool) (fuel : int) (b : constr) : bool :=
  if Int.le fuel 0 then true else
  match Constr.Unsafe.kind b with
  | Constr.Unsafe.App g _ =>
      if is_k (x.(k_zadd)) g then true
      else if is_k (x.(k_zsub)) g then (if rgt then false else true)
      else if is_zlit b then false
      else (match Constr.Unsafe.kind g with
            | Constr.Unsafe.Constant kg _ =>
                if FSet.mem kg safe then false
                else (match Control.case (fun () => eval red in $b) with
                      | Val (b', _) => if Constr.equal b b' then false else uz_red_sum x safe rgt (Int.sub fuel 1) b'
                      | Err _ => false
                      end)
            | Constr.Unsafe.Var id =>
                (match Control.hyp_value id with
                 | Some _ => (match Control.case (fun () => eval red in $b) with
                              | Val (b', _) => if Constr.equal b b' then false else uz_red_sum x safe rgt (Int.sub fuel 1) b'
                              | Err _ => true
                              end)
                 | None => false
                 end)
            | Constr.Unsafe.Constructor _ _ => false
            | Constr.Unsafe.Rel _ => false
            | _ => true
            end)
  | Constr.Unsafe.Var id =>
      (match Control.hyp_value id with Some v => uz_red_sum x safe rgt (Int.sub fuel 1) v | None => false end)
  | Constr.Unsafe.Constant kg _ =>
      if FSet.mem kg safe then false
      else (match Control.case (fun () => eval red in $b) with
            | Val (b', _) => if Constr.equal b b' then false else uz_red_sum x safe rgt (Int.sub fuel 1) b'
            | Err _ => false
            end)
  | Constr.Unsafe.Constructor _ _ => false
  | Constr.Unsafe.Case _ _ _ _ _ => false
  | Constr.Unsafe.Rel _ => false
  | _ => true
  end.

Ltac2 rec uz_cand (x : sf_ctx) (safe : constant FSet.t) (wsafe : constant FSet.t) (kwa : constant) (ksok : constant)
    (krd : constant) (kwtm : constant) (rgt : bool) (zpos : bool) (t : constr) : bool :=
  let rc := uz_cand x safe wsafe kwa ksok krd kwtm rgt in
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.App f args =>
      (match Constr.Unsafe.kind f with
       | Constr.Unsafe.Constant k _ =>
           if (if Constant.equal k (x.(k_ztobv)) then true else Constant.equal k kwa) then
             (let b := arg_last t in
              (match Constr.Unsafe.kind b with
               | Constr.Unsafe.App g gargs =>
                   if is_k (x.(k_zadd)) g then
                     (let op := if rgt then sf_get gargs 1 else sf_get gargs 0 in
                      if unsigned_ztobv x op then true else u_risky x op)
                   else if is_k (x.(k_zsub)) g then
                     (if rgt then false else
                      (let op := sf_get gargs 0 in if unsigned_ztobv x op then true else u_risky x op))
                   else if is_zlit b then false
                   else (match Constr.Unsafe.kind g with
                         | Constr.Unsafe.Constant kg _ => if FSet.mem kg safe then false else uz_red_sum x safe rgt 6 b
                         | Constr.Unsafe.Var _ => uz_red_sum x safe rgt 6 b
                         | _ => true
                         end)
               | Constr.Unsafe.Var id => (match Control.hyp_value id with Some _ => uz_red_sum x safe rgt 6 b | None => false end)
               | Constr.Unsafe.Constant _ _ => uz_red_sum x safe rgt 6 b
               | Constr.Unsafe.Constructor _ _ => false
               | Constr.Unsafe.Rel _ => false
               | _ => true
               end) || Array.exist (rc true) args)
           else if (if Constant.equal k ksok then true else Constant.equal k krd) then
             (if Int.equal (Array.length args) 4 then
                (if rc true (Array.get args 1) then true else if rc false (Array.get args 2) then true else rc true (Array.get args 3))
              else true)
           else if Constant.equal k kwtm then
             (if Int.equal (Array.length args) 3 then
                (if rc true (Array.get args 0) then true else if rc false (Array.get args 1) then true else rc true (Array.get args 2))
              else true)
           else if FSet.mem k safe then Array.exist (rc true) args
           else if FSet.mem k wsafe then Array.exist (rc false) args
           else if zpos then Array.exist (rc false) args
           else if Constr.Unsafe.is_closed t then true else Array.exist (rc false) args
       | Constr.Unsafe.Constructor c _ =>
           if Constructor.equal c (cof reference:(BV)) then false
           else Array.exist (rc false) args
       | Constr.Unsafe.Ind _ _ => Array.exist (rc false) args
       | Constr.Unsafe.Var id =>
           (match Control.hyp_value id with
            | Some _ => if zpos then Array.exist (rc false) args else if Constr.Unsafe.is_closed t then true else Array.exist (rc false) args
            | None => Array.exist (rc false) args
            end)
       | Constr.Unsafe.Rel _ => Array.exist (rc false) args
       | _ => true
       end)
  | Constr.Unsafe.Var id => if zpos then false else (match Control.hyp_value id with Some _ => true | None => false end)
  | Constr.Unsafe.Constant k _ => if zpos then false else if FSet.mem k safe then false else if FSet.mem k wsafe then false else true
  | Constr.Unsafe.Lambda b body => if rc true (Constr.Binder.type b) then true else rc false body
  | Constr.Unsafe.Prod b body => if rc true (Constr.Binder.type b) then true else rc true body
  | Constr.Unsafe.Case _ _ _ scr brs => if rc true scr then true else Array.exist (rc false) brs
  | Constr.Unsafe.Evar _ _ => false
  | Constr.Unsafe.Rel _ => false
  | Constr.Unsafe.Sort _ => false
  | Constr.Unsafe.Ind _ _ => false
  | Constr.Unsafe.Constructor _ _ => false
  | Constr.Unsafe.Cast c _ _ => rc zpos c
  | _ => true
  end.

Ltac2 sf_uz_cand (rgt : bool) : unit :=
  lazy_match! goal with
  | [ |- ?l = ?r ] =>
      (match Constr.Unsafe.kind r with Constr.Unsafe.Evar _ _ => () | _ => sf_fail "uz_cand: not a small goal" end);
      let x := mk_ctx false in
      if uz_cand x (uz_safe_heads ()) (uz_wsafe_heads ()) (kof reference:(wa)) (kof reference:(store_ok)) (kof reference:(ov_read_bytes))
           (kof reference:(write_to_mem)) rgt false l
      then () else sf_fail "no uz candidate"
  | [ |- _ ] => ()
  end.
Ltac sf_uz_cand_l := ltac2:(sf_uz_cand false).
Ltac sf_uz_cand_r := ltac2:(sf_uz_cand true).

Ltac2 vt_unfold_consts () : constant FSet.t := const_set [
  reference:(v_addi); reference:(v_add); reference:(v_sub); reference:(v_mul); reference:(v_andi); reference:(v_ori);
  reference:(v_xori); reference:(v_and); reference:(v_or); reference:(v_xor); reference:(v_slli); reference:(v_srli);
  reference:(v_srai); reference:(v_sll); reference:(v_srl); reference:(v_sra); reference:(v_lui); reference:(v_auipc);
  reference:(v_addiw); reference:(v_slliw); reference:(v_srliw); reference:(v_sraiw); reference:(v_addw); reference:(v_subw);
  reference:(v_sllw); reference:(v_srlw); reference:(v_sraw); reference:(v_mulh); reference:(v_mulhsu); reference:(v_mulhu);
  reference:(v_mulw); reference:(btgt) ].
Ltac2 rec has_const (ks : constant FSet.t) (t : constr) : bool :=
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.Constant k _ => FSet.mem k ks
  | Constr.Unsafe.App f args => if has_const ks f then true else Array.exist (has_const ks) args
  | Constr.Unsafe.Lambda b body => if has_const ks (Constr.Binder.type b) then true else has_const ks body
  | Constr.Unsafe.Prod b body => if has_const ks (Constr.Binder.type b) then true else has_const ks body
  | Constr.Unsafe.LetIn b v body => if has_const ks (Constr.Binder.type b) then true else if has_const ks v then true else has_const ks body
  | Constr.Unsafe.Case _ _ _ scr brs => if has_const ks scr then true else Array.exist (has_const ks) brs
  | Constr.Unsafe.Cast c _ _ => has_const ks c
  | Constr.Unsafe.Proj _ _ c => has_const ks c
  | Constr.Unsafe.Evar _ _ => false
  | _ => false
  end.
Ltac2 zcons (c : constr) : bool :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.Constructor k _ => Constructor.equal k (cof reference:(Z0))
  | Constr.Unsafe.App f args =>
      (match Constr.Unsafe.kind f with
       | Constr.Unsafe.Constructor k _ =>
           if Int.equal (Array.length args) 1 then
             (if Constructor.equal k (cof reference:(Zpos)) then true else Constructor.equal k (cof reference:(Zneg)))
           else false
       | _ => false
       end)
  | _ => false
  end.
Ltac2 rec fold_redex (x : sf_ctx) (kbin : constant FSet.t) (t : constr) : bool :=
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.App f args =>
      (match Constr.Unsafe.kind f with
       | Constr.Unsafe.Constant k _ =>
           let n := Array.length args in
           (if (if Constant.equal k (x.(k_unsigned)) then true else Constant.equal k (x.(k_signed))) then
              (if Int.equal n 2 then
                 (let b := Array.get args 1 in
                  if head_c (cof reference:(BV)) b then true
                  else if head_k (x.(k_concat)) b then true
                  else if head_k (x.(k_ztobv)) b then zcons (arg_last b)
                  else false)
               else true)
            else if FSet.mem k kbin then
              (if Int.equal n 2 then
                 (let a0 := Array.get args 0 in let a1 := Array.get args 1 in
                  if (if zcons a0 then zcons a1 else false) then true
                  else if Constant.equal k (x.(k_zadd)) then
                    (if zcons a1 then (if head_k (x.(k_zadd)) a0 then zcons (arg_last a0) else false) else false)
                  else false)
               else true)
            else if (if Constant.equal k (x.(k_swrap)) then true else Constant.equal k (x.(k_wrap))) then
              (if Int.equal n 2 then zcons (Array.get args 1) else true)
            else if Constant.equal k (x.(k_ztobv)) then
              (if Int.equal n 2 then
                 (if Constr.equal (Array.get args 0) (x.(c_n64)) then
                    (let b := Array.get args 1 in
                     if head_k (x.(k_zadd)) b then (match Constr.Unsafe.kind (arg_last b) with
                                                     | Constr.Unsafe.Constructor k0 _ => Constructor.equal k0 (cof reference:(Z0))
                                                     | _ => false end)
                     else false)
                  else false)
               else true)
            else false) || Array.exist (fold_redex x kbin) args
       | _ => if fold_redex x kbin f then true else Array.exist (fold_redex x kbin) args
       end)
  | Constr.Unsafe.Lambda b body => if fold_redex x kbin (Constr.Binder.type b) then true else fold_redex x kbin body
  | Constr.Unsafe.Prod b body => if fold_redex x kbin (Constr.Binder.type b) then true else fold_redex x kbin body
  | Constr.Unsafe.LetIn b v body => if fold_redex x kbin v then true else fold_redex x kbin body
  | Constr.Unsafe.Case _ _ _ scr brs => if fold_redex x kbin scr then true else Array.exist (fold_redex x kbin) brs
  | Constr.Unsafe.Cast c _ _ => fold_redex x kbin c
  | Constr.Unsafe.Proj _ _ c => fold_redex x kbin c
  | _ => false
  end.
Ltac2 fold_bin_consts () : constant FSet.t := const_set [
  reference:(Z.shiftl); reference:(Z.shiftr); reference:(Z.land); reference:(Z.lor); reference:(Z.lxor);
  reference:(Z.add); reference:(Z.sub); reference:(Z.mul) ].
Ltac2 sf_need_unfold () : unit :=
  if has_const (vt_unfold_consts ()) (Control.goal ()) then () else sf_fail "no unfold".
Ltac2 sf_need_fold () : unit :=
  if fold_redex (mk_ctx false) (fold_bin_consts ()) (Control.goal ()) then () else sf_fail "no fold".
Ltac sf_need_unfold := ltac2:(sf_need_unfold ()).
Ltac sf_need_fold := ltac2:(sf_need_fold ()).

Ltac sf_vt_litadd := match goal with |- context [@bv_add 64 (Z_to_bv 64 _) (Z_to_bv 64 _)] => rewrite ?lit_add_lit | _ => idtac end.
Ltac sf_vt_w01 := (match goal with |- context [w0] => rewrite ?w0_lit | _ => idtac end);
                  (match goal with |- context [w1] => rewrite ?w1_lit | _ => idtac end).
Ltac sf_vt_unfold := cbv beta iota zeta delta [v_addi v_add v_sub v_mul v_andi v_ori v_xori v_and v_or v_xor
                 v_slli v_srli v_srai v_sll v_srl v_sra v_lui v_auipc
                 v_addiw v_slliw v_srliw v_sraiw v_addw v_subw v_sllw v_srlw v_sraw
                 v_mulh v_mulhsu v_mulhu v_mulw]; unfold btgt.
Ltac sf_vt_uzguard := match goal with |- context [bv_unsigned (Z_to_bv 64 _)] => idtac end.
Ltac sf_vt_uzl := rewrite unsigned_Z_to_bv_add.
Ltac sf_vt_uzr := rewrite unsigned_Z_to_bv_add_r.
Ltac sf_vt_rest :=
  (match goal with |- context [Z_to_bv 64 (bv_unsigned _)] => rewrite ?Z_to_bv_lit_self | _ => idtac end);
  (match goal with |- context [bv_and _ (bv_not _)] => rewrite ?ret_pc_fold | _ => idtac end);
  repeat match goal with
  | |- context [ret_pc (Z_to_bv 64 ?n)] => is_Zlit n;
       replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ])
  end.

Ltac2 Type sf_vt := { vt_x : sf_ctx; vt_uzsafe : constant FSet.t; vt_uzwsafe : constant FSet.t; vt_kwa : constant;
                      vt_ksok : constant; vt_krd : constant; vt_kwtm : constant; vt_unf : constant FSet.t; vt_bin : constant FSet.t }.
Ltac2 mk_vt (x : sf_ctx) : sf_vt :=
  { vt_x := x; vt_uzsafe := uz_safe_heads (); vt_uzwsafe := uz_wsafe_heads (); vt_kwa := kof reference:(wa);
    vt_ksok := kof reference:(store_ok); vt_krd := kof reference:(ov_read_bytes); vt_kwtm := kof reference:(write_to_mem);
    vt_unf := vt_unfold_consts (); vt_bin := fold_bin_consts () }.
Ltac2 vt_uz_cand (v : sf_vt) (rgt : bool) : bool :=
  lazy_match! goal with
  | [ |- ?l = ?r ] =>
      (match Constr.Unsafe.kind r with
       | Constr.Unsafe.Evar _ _ =>
           uz_cand (v.(vt_x)) (v.(vt_uzsafe)) (v.(vt_uzwsafe)) (v.(vt_kwa)) (v.(vt_ksok)) (v.(vt_krd)) (v.(vt_kwtm)) rgt false l
       | _ => true
       end)
  | [ |- _ ] => true
  end.
Ltac2 rec vt_uz_loop (v : sf_vt) (rgt : bool) : unit :=
  if vt_uz_cand v rgt then
    (match Control.case (fun () => if rgt then ltac1:(sf_vt_uzr) else ltac1:(sf_vt_uzl)) with
     | Val _ => vt_uz_loop v rgt
     | Err _ => ()
     end)
  else ().
Ltac2 sf_vnorm_tail2 (v : sf_vt) : unit :=
  ltac1:(sf_vt_litadd);
  ltac1:(sf_vt_w01);
  (if has_const (v.(vt_unf)) (Control.goal ()) then ltac1:(sf_vt_unfold) else ());
  (match Control.case (fun () => ltac1:(sf_vt_uzguard)) with
   | Val _ => vt_uz_loop v false; vt_uz_loop v true
   | Err _ => ()
   end);
  (if fold_redex (v.(vt_x)) (v.(vt_bin)) (Control.goal ()) then ltac1:(fold_closed_in_goal) else ());
  ltac1:(sf_vt_rest).
Ltac2 sf_vnorm_for2 (v : sf_vt) (i : constr) : unit :=
  let iv := Ltac1.of_constr i in
  ltac1:(iv |- vnorm_rw_for iv) iv;
  sf_vnorm_tail2 v.


Ltac2 sf_lhs () : constr := lazy_match! goal with [ |- ?l = _ ] => l end.
Ltac2 sf_norm_load2 (v : sf_vt) (z : bool) (i : constr) : unit :=
  ltac1:(cbv beta delta [sf_load_goal]); sf_vnorm_for2 v i; ltac1:(solve_load);
  let x := v.(vt_x) in
  (if bad (ctx_mode x false) (sf_lhs ()) then (ltac1:(simp_regs); sf_vnorm_for2 v i) else ());
  if z then
    (let xz := ctx_mode x true in
     if bad xz (sf_lhs ()) then ltac1:(zsimp)
     else if (xz.(idioms_seen)).(contents) then ltac1:(zsimp) else ())
  else ().
Ltac2 sf_norm_store2 (v : sf_vt) (i : constr) : unit :=
  ltac1:(cbv beta delta [sf_store_goal]); sf_vnorm_for2 v i; ltac1:(solve_store);
  let x := v.(vt_x) in
  if bad (ctx_mode x false) (sf_lhs ()) then (ltac1:(simp_regs); sf_vnorm_for2 v i) else ().

Ltac2 small_goal (pass : unit -> unit) (t : constr) (ty : constr) : ident * constr :=
  let h := Fresh.in_goal @sfE in
  let hv := Ltac1.of_ident h in
  let tv := Ltac1.of_constr t in
  let tyv := Ltac1.of_constr ty in
  ltac1:(hv tv tyv |- eassert (hv : tv = (_ : tyv))) hv tv tyv;
  let cap := { contents := None } in
  Control.focus 1 1 (fun () =>
    pass ();
    lazy_match! goal with [ |- ?l = _ ] => cap.(contents) := Some l end;
    Std.reflexivity ());
  match cap.(contents) with Some l => (h, l) | None => sf_fail "small_goal" end.

Ltac2 goal_lhs () : constr := lazy_match! goal with [ |- ?l = _ ] => l end.

Ltac2 sf_passes (x : sf_ctx) (z : bool) (i : constr) : unit :=
  let iv := Ltac1.of_constr i in
  let v := mk_vt x in
  sf_vnorm_for2 v i;
  (if bad (ctx_mode x false) (goal_lhs ()) then (ltac1:(simp_regs); sf_vnorm_for2 v i) else ());
  if z then
    (let xz := ctx_mode x true in
     if bad xz (goal_lhs ()) then ltac1:(zsimp)
     else if (xz.(idioms_seen)).(contents) then ltac1:(zsimp) else ())
  else ().

Ltac2 sf_zpasses (x : sf_ctx) : unit :=
  let xz := ctx_mode x true in
  if bad xz (goal_lhs ()) then ltac1:(zsimp)
  else if (xz.(idioms_seen)).(contents) then ltac1:(zsimp) else ().

Ltac2 gref (r : Std.reference) : constr := Env.instantiate r.

Ltac2 mk_rel (n : int) : constr := Constr.Unsafe.make (Constr.Unsafe.Rel n).
Ltac2 mk_app (f : constr) (a : constr array) : constr := Constr.Unsafe.make (Constr.Unsafe.App f a).
Ltac2 mk_lam (id : ident) (ty : constr) (body : constr) : constr :=
  Constr.Unsafe.make (Constr.Unsafe.Lambda (Constr.Binder.make (Some id) ty) body).
Ltac2 mk_arr (a : constr) (b : constr) : constr :=
  Constr.Unsafe.make (Constr.Unsafe.Prod (Constr.Binder.make None a) b).


Ltac2 w0_rhs () : constr := lazy_match! Constr.type '@w0_lit with _ = ?rhs => rhs end.

Ltac2 rec subst_w0 (w0c : constr) (z0 : constr) (c : constr) : constr :=
  if Constr.equal c w0c then z0 else Constr.Unsafe.map (subst_w0 w0c z0) c.

Ltac2 zlit_add (a : constr) (b : constr) : constr :=
  match zlit_int a, zlit_int b with
  | Some x, Some y =>
      if Int.lt (Int.abs x) 1073741824 then (if Int.lt (Int.abs y) 1073741824 then int_zlit (Int.add x y) else
        let t := Constr.Unsafe.make (Constr.Unsafe.App (Env.instantiate reference:(Z.add)) [| a; b |]) in eval cbv in $t)
      else let t := Constr.Unsafe.make (Constr.Unsafe.App (Env.instantiate reference:(Z.add)) [| a; b |]) in eval cbv in $t
  | _, _ => let t := Constr.Unsafe.make (Constr.Unsafe.App (Env.instantiate reference:(Z.add)) [| a; b |]) in eval cbv in $t
  end.
Ltac2 signed_lit (imm : constr) : constr :=
  match imm_signed imm with
  | Some k => int_zlit k
  | None => let t := Constr.Unsafe.make (Constr.Unsafe.App (Env.instantiate reference:(bv_signed)) [| sf_get (app_args imm) 0; imm |]) in
            eval vm_compute in $t
  end.
Ltac2 direct_pc (x : sf_ctx) (i : constr) (pc : constr) (sz : constr) (pc1 : constr) : (constr * constr option) option :=
  let ztobv := gref reference:(Z_to_bv) in
  let n64 := x.(c_n64) in
  let zrefl t := mk_app (gref reference:(eq_refl)) [| gref reference:(Z); t |] in
  lazy_match! i with
  | Jalr _ _ _ => None
  | Jal _ ?imm =>
      let t := zlit_add pc (signed_lit imm) in
      lazy_match! pc1 with
      | @bv_add 64 (Z_to_bv 64 ?p) (@sext ?n 64 ?imm') =>
          Some (mk_app ztobv [| n64; t |], Some (mk_app (gref reference:(sf_btgt)) [| p; t; n; imm'; zrefl t |]))
      | _ => None
      end
  | Branch _ _ _ ?imm =>
      match Constr.Unsafe.kind pc1 with
      | Constr.Unsafe.Case ci ret iv c brs =>
          if Int.equal (Array.length brs) 2 then
            lazy_match! (sf_get brs 0) with
            | @bv_add 64 (Z_to_bv 64 ?p) (@sext ?n 64 ?imm') =>
                lazy_match! (sf_get brs 1) with
                | @bv_add 64 (Z_to_bv 64 _) (Z_to_bv 64 ?sz') =>
                    let t := zlit_add pc (signed_lit imm) in
                    let f := zlit_add pc sz in
                    let c' := subst_w0 (gref reference:(w0)) (mk_app ztobv [| n64; gref reference:(Z0) |]) c in
                    if bad x c' then None else
                    Some (Constr.Unsafe.make (Constr.Unsafe.Case ci ret iv c' [| mk_app ztobv [| n64; t |]; mk_app ztobv [| n64; f |] |]),
                          Some (mk_app (gref reference:(sf_branch_pc)) [| c'; p; t; f; sz'; n; imm'; zrefl t; zrefl f |]))
                | _ => None
                end
            | _ => None
            end
          else None
      | _ => None
      end
  | _ => let t := zlit_add pc sz in Some (mk_app ztobv [| n64; t |], None)
  end.

Ltac2 vm_eq (ty : constr) (t : constr) (v : constr) : constr :=
  Constr.Unsafe.make (Constr.Unsafe.Cast (mk_app (gref reference:(eq_refl)) [| ty; v |]) Constr.Cast.vm
                                          (mk_app (gref reference:(eq)) [| ty; t; v |])).

Ltac2 rec tree_leaves_p (t : constr) (rp : bool list) : (bool list * constr) list :=
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.App h args =>
      if Int.equal (Array.length args) 4 then
        let vs := match Constr.Unsafe.kind (sf_get args 2) with
                  | Constr.Unsafe.App _ sargs => if Int.equal (Array.length sargs) 2 then [(List.rev rp, sf_get sargs 1)] else []
                  | _ => []
                  end in
        List.append (tree_leaves_p (sf_get args 1) (false :: rp)) (List.append vs (tree_leaves_p (sf_get args 3) (true :: rp)))
      else []
  | _ => []
  end.

Ltac2 rec dirty_leaves (x : sf_ctx) (trig : constr list ref) (skip : bool list option) (t : constr) (rp : bool list) (acc : (bool list * constr) list)
  : (bool list * constr) list :=
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.App _ args =>
      if Int.equal (Array.length args) 4 then
        let acc := dirty_leaves x trig skip (Array.get args 1) (false :: rp) acc in
        let acc := match Constr.Unsafe.kind (Array.get args 2) with
          | Constr.Unsafe.App _ sargs =>
              if Int.equal (Array.length sargs) 2 then
                let l := Array.get sargs 1 in
                match Constr.Unsafe.kind l with
                | Constr.Unsafe.Var _ => acc
                | _ =>
                    let p := List.rev rp in
                    if (match skip with Some sp => path_eq p sp | None => false end) then acc
                    else
                      let uz0 := (x.(uz_seen)).(contents) in
                      let id0 := (x.(idioms_seen)).(contents) in
                      (x.(idioms_seen)).(contents) := false;
                      if bad x l then ((x.(uz_seen)).(contents) := uz0; (if id0 then (x.(idioms_seen)).(contents) := true else ()); (p, l) :: acc)
                      else
                        ((if (x.(idioms_seen)).(contents) then trig.(contents) := l :: trig.(contents)
                          else (x.(idioms_seen)).(contents) := id0);
                         acc)
                end
              else acc
          | _ => acc
          end in
        dirty_leaves x trig skip (Array.get args 3) (true :: rp) acc
      else acc
  | _ => acc
  end
with path_eq (a : bool list) (b : bool list) : bool :=
  match a, b with
  | [], [] => true
  | x :: a', y :: b' => if Bool.equal x y then path_eq a' b' else false
  | _, _ => false
  end.

Ltac2 leaf_cbv (c : constr) : constr :=
  eval cbv beta iota zeta delta [lift_result interp_eff0 exec with_pc with_regs with_fregs with_fcsr with_resv
     rget rset fget fset c_regs c_fregs c_pc c_fcsr c_resv MS_of_core load_val store_val branch_taken inval_resv
     width_bytes accrue fari_d fcmp_d fari_s fcmp_s] in $c.

Ltac2 norm_mem (pass : unit -> unit) (t : constr) (ty : constr) : ident * constr :=
  let (h, l) := small_goal pass t ty in
  lazy_match! l with
  | Some ?e => (h, e)
  | _ => sf_fail "norm_mem"
  end.



Ltac2 mk_congr (ty : constr) (body : constr) (comps : (constr * constr * constr) list) : constr :=
  let k := List.length comps in
  let wd := mk_app (gref reference:(bv)) [| '(64%N) |] in
  let rec lams j b := if Int.equal j 0 then b else lams (Int.sub j 1) (mk_lam @x wd b) in
  let fn := lams k body in
  let pfs := List.map (fun (_, _, p) => p) comps in
  let inter := List.flat_map (fun (a, b, _) => [a; b]) comps in
  match comps with
  | [] => mk_app (gref reference:(sf_refl)) [| body |]
  | _ =>
      let fe := match k with
                | 1 => gref reference:(sf_cong1) | 2 => gref reference:(sf_cong2) | 3 => gref reference:(sf_cong3)
                | 4 => gref reference:(sf_cong4) | 5 => gref reference:(sf_cong5)
                | _ => sf_fail "too many components"
                end in
      mk_app fe (Array.of_list (List.append [fn] (List.append inter pfs)))
  end.

Ltac2 rec tup (l : (constr * constr) list) : constr * constr :=
  match l with
  | [] => sf_fail "tup"
  | [p] => p
  | p :: rest =>
      let (ty, v) := p in
      let (tyr, tr) := tup rest in
      (mk_app (gref reference:(prod)) [| ty; tyr |], mk_app (gref reference:(pair)) [| ty; tyr; v; tr |])
  end.
Ltac2 rec tup_ty (l : constr list) : constr :=
  match l with
  | [] => sf_fail "tup_ty"
  | [ty] => ty
  | ty :: rest => mk_app (gref reference:(prod)) [| ty; tup_ty rest |]
  end.
Ltac2 rec tup_proj (l : constr list) (t : constr) : constr list :=
  match l with
  | [] => []
  | [_] => [t]
  | ty :: rest =>
      let tyr := tup_ty rest in
      mk_app (gref reference:(fst)) [| ty; tyr; t |] :: tup_proj rest (mk_app (gref reference:(snd)) [| ty; tyr; t |])
  end.
Ltac2 rec untup (n : int) (t : constr) : constr list :=
  if Int.le n 1 then [t] else
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.App f args =>
      if Int.equal (Array.length args) 4 then sf_get args 2 :: untup (Int.sub n 1) (sf_get args 3) else sf_fail "untup"
  | _ => sf_fail "untup"
  end.
Ltac2 pair_eq1 (ta : constr) (tb : constr) (a : constr) (a' : constr) (b : constr) (b' : constr) (h : constr) : constr :=
  mk_app (gref reference:(sf_pair_eq1)) [| ta; tb; a; a'; b; b'; h |].
Ltac2 pair_eq2 (ta : constr) (tb : constr) (a : constr) (a' : constr) (b : constr) (b' : constr) (h : constr) : constr :=
  mk_app (gref reference:(sf_pair_eq2)) [| ta; tb; a; a'; b; b'; h |].

Ltac2 Type sf_comp := { c_path : bool list option ; c_raw : constr }.

Ltac2 rec holes (t : constr) (paths : bool list list) (k : int) : constr :=
  match paths with
  | [] => t
  | p :: ps => holes (tree_set p (mk_rel k) t) ps (Int.sub k 1)
  end.


Ltac2 zlit_eq0 (c : constr) : bool :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.Constructor _ _ => true
  | _ => false
  end.

Ltac2 direct_add_tail (x : sf_ctx) (z : bool) (v : constr) (a : constr) (n : constr) (imm : constr) (base : constr)
    : (constr * constr) option :=
  let ztobv := gref reference:(Z_to_bv) in
  let n64 := x.(c_n64) in
  let wd := mk_app (gref reference:(bv)) [| n64 |] in
  let zt := gref reference:(Z) in
  let etrans a b c p q := mk_app (gref reference:(eq_trans)) [| wd; a; b; c; p; q |] in
  let fzw (e1 : constr) (e2 : constr) (p : constr) :=
    mk_app (gref reference:(f_equal)) [| zt; wd; mk_app ztobv [| n64 |]; e1; e2; p |] in
      if bad (ctx_mode x z) a then None else
      let k := signed_lit imm in
      let zadd p q := mk_app (gref reference:(Z.add)) [| p; q |] in
      let uns t := mk_app (gref reference:(bv_unsigned)) [| n64; t |] in
      match Constr.Unsafe.kind a with
      | Constr.Unsafe.Constant _ _ =>
          if Constr.equal a (gref reference:(w0)) then Some (mk_app ztobv [| n64; k |], base) else None
      | Constr.Unsafe.Var id =>
          (match Control.hyp_value id with
           | Some _ => None
           | None =>
               if zlit_eq0 k then Some (a, etrans v (mk_app ztobv [| n64; zadd (uns a) k |]) a base (mk_app (gref reference:(Z_to_bv_plus0)) [| a |]))
               else Some (mk_app ztobv [| n64; zadd (uns a) k |], base)
           end)
      | Constr.Unsafe.App h args =>
          if Constr.equal h ztobv then
            if Int.equal (Array.length args) 2 then
              if Constr.equal (Array.get args 0) n64 then
                let e := Array.get args 1 in
                let p1 := etrans v (mk_app ztobv [| n64; zadd (uns a) k |]) (mk_app ztobv [| n64; zadd e k |]) base
                                 (mk_app (gref reference:(unsigned_Z_to_bv_add)) [| e; k |]) in
                if is_zlit e then
                  let c := zlit_add e k in
                  (if z then (lazy_match! (eval cbv in (Z.leb 18446744073709551616 $c)) with true => None | _ => Some (mk_app ztobv [| n64; c |], p1) end)
                   else Some (mk_app ztobv [| n64; c |], p1))
                else if (if head_k (x.(k_zadd)) e then is_zlit (arg_last e) else false) then
                  let ea := app_args e in
                  let y := Array.get ea 0 in let a' := Array.get ea 1 in
                  let c' := zlit_add a' k in
                  let p2 := etrans v (mk_app ztobv [| n64; zadd e k |]) (mk_app ztobv [| n64; zadd y c' |]) p1
                              (fzw (zadd e k) (zadd y (zadd a' k))
                                   (mk_app (gref reference:(eq_sym)) [| zt; zadd y (zadd a' k); zadd e k;
                                                                       mk_app (gref reference:(Z.add_assoc)) [| y; a'; k |] |])) in
                  if zlit_eq0 c' then
                    let p3 := etrans v (mk_app ztobv [| n64; zadd y c' |]) (mk_app ztobv [| n64; y |]) p2
                                (fzw (zadd y c') y (mk_app (gref reference:(Z.add_0_r)) [| y |])) in
                    (if head_k (x.(k_unsigned)) y then
                       (let zz := arg_last y in
                        if Constr.equal (sf_get (app_args y) 0) n64 then
                          Some (zz, etrans v (mk_app ztobv [| n64; y |]) zz p3 (mk_app (gref reference:(Z_to_bv_lit_self)) [| zz |]))
                        else None)
                     else Some (mk_app ztobv [| n64; y |], p3))
                  else Some (mk_app ztobv [| n64; zadd y c' |], p2)
                else if zlit_eq0 k then
                  Some (a, etrans v (mk_app ztobv [| n64; zadd e k |]) a p1 (fzw (zadd e k) e (mk_app (gref reference:(Z.add_0_r)) [| e |])))
                else Some (mk_app ztobv [| n64; zadd e k |], p1)
              else None
            else None
          else None
      | _ => None
      end.
Ltac2 direct_addi (x : sf_ctx) (z : bool) (v : constr) : (constr * constr) option :=
  lazy_match! v with
  | alu64 ALU_ADD ?a (@sext ?n 64 ?imm) => direct_add_tail x z v a n imm (mk_app (gref reference:(alu_addi)) [| a; n; imm |])
  | _ => None
  end.
Ltac2 direct_addr (x : sf_ctx) (v : constr) : (constr * constr) option :=
  lazy_match! v with
  | @bv_add 64 ?a (@sext ?n 64 ?imm) => direct_add_tail x false v a n imm (mk_app (gref reference:(b_addsext)) [| a; n; imm |])
  | _ => None
  end.

Ltac2 sf_addr_expr (x : sf_ctx) (a : constr) : constr :=
  match Constr.Unsafe.kind a with
  | Constr.Unsafe.App h args =>
      if is_k (x.(k_ztobv)) h then
        (if Int.equal (Array.length args) 2 then (if Constr.equal (Array.get args 0) (x.(c_n64)) then Array.get args 1
         else mk_app (gref reference:(Z.add)) [| mk_app (gref reference:(bv_unsigned)) [| x.(c_n64); a |]; gref reference:(Z0) |])
         else mk_app (gref reference:(Z.add)) [| mk_app (gref reference:(bv_unsigned)) [| x.(c_n64); a |]; gref reference:(Z0) |])
      else if is_k (kof reference:(wa)) h then Array.get args 0
      else mk_app (gref reference:(Z.add)) [| mk_app (gref reference:(bv_unsigned)) [| x.(c_n64); a |]; gref reference:(Z0) |]
  | _ => mk_app (gref reference:(Z.add)) [| mk_app (gref reference:(bv_unsigned)) [| x.(c_n64); a |]; gref reference:(Z0) |]
  end.
Ltac2 zsub_lit (a : constr) (b : constr) : constr :=
  let t := mk_app (gref reference:(Z.sub)) [| a; b |] in eval vm_compute in $t.
Ltac2 sf_addr_diff (x : sf_ctx) (e : constr) (a : constr) : constr option :=
  let zadd2 (t : constr) : (constr * constr) option :=
    match Constr.Unsafe.kind t with
    | Constr.Unsafe.App h args => if is_k (x.(k_zadd)) h then (if Int.equal (Array.length args) 2 then Some (Array.get args 0, Array.get args 1) else None) else None
    | _ => None
    end in
  match zadd2 e with
  | Some (xx, c1) =>
      (match zadd2 a with
       | Some (xa, c2) =>
           if Constr.equal xa xx then (if zcons c1 then (if zcons c2 then Some (zsub_lit c1 c2) else None) else None)
           else if Constr.equal a xx then (if zcons c1 then Some c1 else None)
           else (if zcons e then (if zcons a then Some (zsub_lit e a) else None) else None)
       | None =>
           if Constr.equal a xx then (if zcons c1 then Some c1 else None)
           else (if zcons e then (if zcons a then Some (zsub_lit e a) else None) else None)
       end)
  | None =>
      (match zadd2 a with
       | Some (xa, c2) =>
           if Constr.equal xa e then (if zcons c2 then Some (eval vm_compute in (Z.opp $c2)) else None)
           else if Constr.equal a e then Some (gref reference:(Z0))
           else (if zcons e then (if zcons a then Some (zsub_lit e a) else None) else None)
       | None =>
           if Constr.equal a e then Some (gref reference:(Z0))
           else (if zcons e then (if zcons a then Some (zsub_lit e a) else None) else None)
       end)
  end.

Ltac2 sf_find_chunk (x : sf_ctx) (segs : constr) (m : constr) (e : constr) (n : constr) : (constr * constr * constr * constr * constr) option :=
  let krw := kof reference:(rw_cells) in
  let res := { contents := None } in
  let stop := { contents := false } in
  List.iter (fun (id, body, ty) =>
    if stop.(contents) then () else
    match body with
    | Some _ => ()
    | None =>
        match Constr.Unsafe.kind ty with
        | Constr.Unsafe.App h args =>
            if is_k krw h then
              (if Int.equal (Array.length args) 4 then
                 (if Constr.equal (Array.get args 0) segs then
                   (if Constr.equal (Array.get args 1) m then
                     (let a := Array.get args 2 in let cs0 := Array.get args 3 in
                      match sf_addr_diff x e a with
                      | None => ()
                      | Some k =>
                          let inr := eval vm_compute in (andb (Z.leb 0 $k) (cells_reach $cs0 ($k + Z.of_nat $n))) in
                          if Constr.equal inr 'true then
                            (let kn := eval vm_compute in (Z.to_nat $k) in
                             let ok := eval cbv beta iota zeta delta [cb_split cb_split_ok cb_pieces csize Nat.eqb Nat.ltb Nat.leb Nat.sub Nat.add andb app] in (cb_split_ok $cs0 $kn $n) in
                             if Constr.equal ok 'true then
                               (stop.(contents) := true;
                                let cs2 := eval cbv beta iota zeta delta [cb_split cb_split_ok cb_pieces csize Nat.eqb Nat.ltb Nat.leb Nat.sub Nat.add andb app] in (cb_split $cs0 $kn $n) in
                                let (hp, cs) := if Constr.equal cs2 cs0 then (Control.hyp id, cs0)
                                  else (mk_app (gref reference:(rw_cells_cb_split)) [| segs; m; a; cs0; cs2; kn; n; Control.hyp id;
                                          mk_app (gref reference:(eq_refl)) [| gref reference:(bool); gref reference:(true) |];
                                          mk_app (gref reference:(eq_refl)) [| mk_app (gref reference:(list)) [| gref reference:(cell) |]; cs2 |] |], cs2) in
                                let c := eval cbv beta iota zeta delta [cell_at csize Nat.eqb Nat.ltb Nat.leb Nat.sub Nat.add] in (cell_at $cs $kn) in
                                lazy_match! c with
                                | Some ?c0 => res.(contents) := Some (hp, a, cs, kn, c0)
                                | _ => ()
                                end)
                             else ())
                          else ()
                      end)
                   else ())
                 else ())
               else ())
            else ()
        | _ => ()
        end
    end) (List.rev (Control.hyps ()));
  res.(contents).

Ltac2 sf_addr_premise (x : sf_ctx) (a : constr) (an : constr) (pn : constr) (aA : constr) (kn : constr) : constr option :=
  let zt := gref reference:(Z) in
  let ofn := mk_app (gref reference:(Z.of_nat)) [| kn |] in
  let target := mk_app (gref reference:(Z.add)) [| aA; ofn |] in
  let zrefl t := mk_app (gref reference:(eq_refl)) [| zt; t |] in
  let zadd2 (t : constr) : (constr * constr) option :=
    match Constr.Unsafe.kind t with
    | Constr.Unsafe.App h args => if is_k (x.(k_zadd)) h then (if Int.equal (Array.length args) 2 then Some (Array.get args 0, Array.get args 1) else None) else None
    | _ => None
    end in
  let peq (ee : constr) : constr option :=
    match zadd2 ee, zadd2 aA with
    | Some (xx, c1), Some (xa, c2) =>
        if Constr.equal xx xa then Some (mk_app (gref reference:(sf_ad1)) [| xx; c1; c2; kn; zrefl c1 |])
        else if Constr.equal aA xx then Some (mk_app (gref reference:(sf_ad2)) [| xx; c1; kn; zrefl c1 |])
        else if zcons ee then (if zcons aA then Some (zrefl ee) else None) else None
    | Some (xx, c1), None =>
        if Constr.equal aA xx then Some (mk_app (gref reference:(sf_ad2)) [| xx; c1; kn; zrefl c1 |])
        else if zcons ee then (if zcons aA then Some (zrefl ee) else None) else None
    | None, Some (xa, c2) =>
        if Constr.equal xa ee then Some (mk_app (gref reference:(sf_ad3)) [| ee; c2; kn; zrefl (gref reference:(Z0)) |])
        else if zcons ee then (if zcons aA then Some (zrefl ee) else None) else None
    | None, None =>
        if Constr.equal aA ee then Some (mk_app (gref reference:(sf_ad4)) [| ee; kn; zrefl (gref reference:(Z0)) |])
        else if zcons ee then (if zcons aA then Some (zrefl ee) else None) else None
    end in
  match Constr.Unsafe.kind an with
  | Constr.Unsafe.App h args =>
      if is_k (x.(k_ztobv)) h then
        (if Int.equal (Array.length args) 2 then
           (if Constr.equal (Array.get args 0) (x.(c_n64)) then
              (let ee := Array.get args 1 in
               match peq ee with
               | Some pe => Some (mk_app (gref reference:(sf_addr_ztobv)) [| a; ee; target; pn; pe |])
               | None => None
               end)
            else None)
         else None)
      else None
  | Constr.Unsafe.Var _ =>
      let ux := mk_app (gref reference:(bv_unsigned)) [| x.(c_n64); an |] in
      (match zadd2 aA with
       | Some (xa, c2) =>
           if Constr.equal xa ux then Some (mk_app (gref reference:(sf_addr_var)) [| a; an; target; pn;
                                              mk_app (gref reference:(sf_ad3)) [| ux; c2; kn; zrefl (gref reference:(Z0)) |] |])
           else None
       | None =>
           if Constr.equal aA ux then Some (mk_app (gref reference:(sf_addr_var)) [| a; an; target; pn;
                                             mk_app (gref reference:(sf_ad4)) [| ux; kn; zrefl (gref reference:(Z0)) |] |])
           else None
       end)
  | _ => None
  end.

Ltac2 sf_direct_load (x : sf_ctx) (z : bool) (segs : constr) (m : constr) (a : constr) (nb : constr) (fl : constr) (n : constr)
    : (constr * constr) option :=
  if Bool.neg (Constr.equal n (x.(c_n64))) then None
  else if Bool.neg (Constr.equal nb '8%nat) then None
  else if Bool.neg (Constr.equal fl '(fun bs : list byte => @bv_extract 64 0 64 (le_bytes_to_word bs))) then None
  else
  match direct_addr x a with
  | None => None
  | Some (an, pn) =>
      let e := sf_addr_expr x an in
      match sf_find_chunk x segs m e nb with
      | None => None
      | Some (h, aA, cs, kn, c0) =>
          lazy_match! c0 with
          | C8 ?v =>
              let sv := mk_app (gref reference:(Some)) [| mk_app (gref reference:(bv)) [| x.(c_n64) |]; v |] in
              if bad (ctx_mode x false) sv then None
              else if (if z then (let xz := ctx_mode x true in if bad xz sv then true else (xz.(idioms_seen)).(contents)) else false) then None
              else
              match sf_addr_premise x a an pn aA kn with
              | None => None
              | Some pa =>
                  let ocell := mk_app (gref reference:(option)) [| gref reference:(cell) |] in
                  let pc := mk_app (gref reference:(eq_refl)) [| ocell; mk_app (gref reference:(Some)) [| gref reference:(cell); c0 |] |] in
                  Some (v, mk_app (gref reference:(sf_load8_direct)) [| segs; m; aA; cs; kn; v; a; h; pc; pa |])
              end
          | _ => None
          end
      end
  end.

Ltac2 sf_direct_store (x : sf_ctx) (segs : constr) (m : constr) (a : constr) (nb : constr) (n : constr) (v : constr)
    : (constr * constr) option :=
  if Bool.neg (Constr.equal n (x.(c_n64))) then None
  else if Bool.neg (Constr.equal nb '8%nat) then None
  else if Bool.neg (match Constr.Unsafe.kind v with
                    | Constr.Unsafe.Var id => (match Control.hyp_value id with Some _ => false | None => true end)
                    | Constr.Unsafe.Constant _ _ => Constr.equal v (gref reference:(w0))
                    | Constr.Unsafe.App h args =>
                        if is_k (x.(k_ztobv)) h then
                          (if Int.equal (Array.length args) 2 then
                             (if Constr.equal (Array.get args 0) (x.(c_n64)) then Bool.neg (zcons (Array.get args 1)) else false)
                           else false)
                        else false
                    | _ => false
                    end) then None
  else
  match direct_addr x a with
  | None => None
  | Some (an, pn) =>
      let e := sf_addr_expr x an in
      match sf_find_chunk x segs m e nb with
      | None => None
      | Some (h, aA, cs, kn, c0) =>
          let sz := eval cbv beta iota delta [csize] in (csize $c0) in
          if Bool.neg (Constr.equal sz '8%nat) then None else
          let wa_ := mk_app (gref reference:(wa)) [| mk_app (gref reference:(Z.add)) [| aA; mk_app (gref reference:(Z.of_nat)) [| kn |] |] |] in
          let isw0 := Constr.equal v (gref reference:(w0)) in
          let mn := if isw0 then mk_app (gref reference:(write_to_mem)) [| m; wa_; mk_app (gref reference:(Z_to_le_bytes)) [| '8%nat; gref reference:(Z0) |] |]
                    else mk_app (gref reference:(write_to_mem)) [| m; wa_; mk_app (gref reference:(Lib.Mem.le8)) [| v |] |] in
          let sm := mk_app (gref reference:(Some)) [| '(word -> option byte); mn |] in
          if (if isw0 then (if bad (ctx_mode x false) wa_ then true else bad (ctx_mode x false) m) else bad (ctx_mode x false) sm) then None else
          match sf_addr_premise x a an pn aA kn with
          | None => None
          | Some pa =>
              let ocell := mk_app (gref reference:(option)) [| gref reference:(cell) |] in
              let pc := mk_app (gref reference:(eq_refl)) [| ocell; mk_app (gref reference:(Some)) [| gref reference:(cell); c0 |] |] in
              let pz := mk_app (gref reference:(eq_refl)) [| gref reference:(nat); '8%nat |] in
              if isw0 then Some (mn, mk_app (gref reference:(sf_store8_direct0)) [| segs; m; aA; cs; kn; c0; a; h; pc; pz; pa |])
              else Some (mn, mk_app (gref reference:(sf_store8_direct)) [| segs; m; aA; cs; kn; c0; a; v; h; pc; pz; pa |])
          end
      end
  end.

Ltac2 sf_step_ (ph : int ref) (z : bool) : unit :=
  let stop (k : int) := ph.(contents) := k; stop k in
  lazy_match! goal with
  | [ |- evt ?segs ?q (MS ?r ?f (Z_to_bv 64 ?pc) ?fc ?rv ?m ?ro) ] =>
    stop 1;
    let fw := tm "fetch" (fun () => eval vm_compute in (fetch_word $segs (Z_to_bv 64 $pc))) in
    let w := lazy_match! fw with Some ?w => w | _ => sf_fail "no instruction" end in
    (match reg_int w with
     | Some n => if Int.equal n 115 then sf_fail "ecall" else ()
     | None => let ec := eval vm_compute in (is_ecall $w) in (lazy_match! ec with false => () | _ => sf_fail "ecall" end)
     end);
    let d := tm "decode" (fun () => eval vm_compute in (decode_any $w)) in
    let (i, sz) := lazy_match! d with Some (?i, ?sz) => (i, sz) | _ => sf_fail "undecodable" end in
    let rd := lazy_match! i with
      | OpImm _ ?rd _ _ => Some rd | ShiftImm _ ?rd _ _ => Some rd | Op _ ?rd _ _ => Some rd | OpImm32 ?rd _ _ => Some rd
      | ShiftImm32 _ ?rd _ _ => Some rd | Op32 _ ?rd _ _ => Some rd | Lui ?rd _ => Some rd | Auipc ?rd _ => Some rd
      | Mul _ ?rd _ _ => Some rd | Mul32 _ ?rd _ _ => Some rd | Jal ?rd _ => Some rd | Jalr ?rd _ _ => Some rd
      | Load _ _ ?rd _ _ => Some rd
      | Branch _ _ _ _ => None | Store _ _ _ _ => None
      | _ => sf_fail "unsupported instruction"
      end in
    let rd := match rd with
      | Some rd => (match reg_int rd with Some n => if Int.equal n 0 then None else Some rd | None => sf_fail "rd" end)
      | None => None
      end in
    (if is_concrete_map r then () else sf_fail "symbolic register file");
    stop 2;
    let body := tm "exec_abs" (fun () => exec_abs sz i f pc fc rv) in
    let ru := lazy_match! r with mkR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => eval cbv beta iota delta [mkR] in $r | _ => r end in
    let hit := { contents := false } in
    let body := tm "resolve" (fun () => resolve (kof reference:(reg_get)) (kof reference:(bvmap_set)) ru 0 body hit) in
    let rnew := if hit.(contents) then ru else r in
    let body := Constr.Unsafe.substnl [rnew] 0 body in
    stop 3;
    let x := tm "mk_ctx" (fun () => mk_ctx z) in
    let qchk := match Constr.Unsafe.kind q with Constr.Unsafe.Evar _ _ => [] | _ => [q] end in
    let trig := { contents := [] } in
    let bad_t (t : constr) : bool :=
      let id0 := (x.(idioms_seen)).(contents) in
      (x.(idioms_seen)).(contents) := false;
      let r := bad x t in
      (if (x.(idioms_seen)).(contents) then (if r then () else trig.(contents) := t :: trig.(contents))
       else (x.(idioms_seen)).(contents) := id0);
      (if id0 then (x.(idioms_seen)).(contents) := true else ());
      r in
    (x.(qmode)).(contents) := true;
    (if tm "rest" (fun () => List.exist (fun t => if bad_t t then (if sf_debug then printf "STEPFAST-BADREST: %t@ CULPRIT: %t" t (bad_culprit x t) else ()); true else false)
                                        qchk) then ((x.(qmode)).(contents) := false; sf_fail "rest not normal") else ());
    (x.(qmode)).(contents) := false;
    (if tm "rest" (fun () => List.exist (fun t => if bad_t t then (if sf_debug then printf "STEPFAST-BADREST: %t@ CULPRIT: %t" t (bad_culprit x t) else ()); true else false)
                                        [f; fc; rv; m; ro]) then sf_fail "rest not normal" else ());
    (if List.exist (fun t => let t' := eval cbv delta [mkR] in $t in if Constr.equal t t' then false else true) [f; fc; rv; m; ro; ru]
     then sf_fail "mkR in state" else ());
    let rdpath := match rd with Some rd => Some (key_path rd) | None => None end in
    stop 4;
    let dirty := tm "dirty" (fun () => List.rev (dirty_leaves x trig rdpath rnew [] [])) in
    stop 5;
    (match trig.(contents) with
     | [] => ()
     | tl =>
       if z then
         (if tm "idioms" (fun () => idioms_hit (List.fold_left (fun acc t => '(($acc, $t))) 'tt (List.rev tl)))
          then sf_fail "idioms" else ())
       else ()
     end);
    let ops := lazy_match! i with
      | OpImm ALU_ADD _ ?a _ => [a] | Op ALU_ADD _ ?a ?b => [a; b]
      | Jalr _ ?a _ => [a] | Load _ _ _ ?a _ => [a] | Store _ ?a _ _ => [a]
      | _ => []
      end in
    let susp_op := List.exist (fun k => match reg_int k with
                             | Some 0 => false
                             | Some _ => let l := tree_get (key_path k) ru in suspicious x l
                             | None => true
                             end) ops in
    (if (x.(uz_seen)).(contents) then
       (if susp_op then
          ((if sf_debug then List.iter (fun k => match reg_int k with Some 0 => () | Some _ => printf "STEPFAST-SUSP: %t" (tree_get (key_path k) ru) | None => () end) ops else ());
           sf_fail "suspicious operand")
        else if List.exist (fun (_, l) => risky x l) dirty then sf_fail "risky dirty leaf" else ())
     else ());
    let dirty := List.map (fun (p, l) => (p, leaf_cbv l)) dirty in
    let iv := Ltac1.of_constr i in
    let (fwp, ecp, dcp) := tm "vmeqs" (fun () =>
      let bv32 := mk_app (gref reference:(bv)) [| x.(c_n32) |] in
      let obv32 := mk_app (gref reference:(option)) [| bv32 |] in
      let iz := mk_app (gref reference:(prod)) [| gref reference:(instr); gref reference:(Z) |] in
      (vm_eq obv32 (mk_app (gref reference:(fetch_word)) [| segs; mk_app (gref reference:(Z_to_bv)) [| x.(c_n64); pc |] |])
                   (mk_app (gref reference:(Some)) [| bv32; w |]),
       vm_eq (gref reference:(bool)) (mk_app (gref reference:(is_ecall)) [| w |]) (gref reference:(false)),
       vm_eq (mk_app (gref reference:(option)) [| iz |]) (mk_app (gref reference:(decode_any)) [| w |])
             (mk_app (gref reference:(Some)) [| iz; mk_app (gref reference:(pair)) [| gref reference:(instr); gref reference:(Z); i; sz |] |]))) in
    let mr := gref reference:(machine_state) in
    let mrr := mk_app (gref reference:(machine_result)) [| mr |] in
    let ok := gref reference:(MachineOk) in
    let cms := gref reference:(MS) in
    let wd := mk_app (gref reference:(bv)) [| x.(c_n64) |] in
    let ty_mem := '(word -> option byte) in
    let clear_hyps := { contents := [] } in
    let joint (pass : unit -> unit) (l : (constr * constr) list) : constr list * constr :=
      let (ty, t) := tup l in
      let (h, tn) := tm "norm" (fun () => small_goal pass t ty) in
      (if sf_timing then printf "NORMED %t ~> %t" t tn else ());
      clear_hyps.(contents) := h :: clear_hyps.(contents);
      (untup (List.length l) tn, Control.hyp h) in
    let dpaths := List.map (fun (p, _) => p) dirty in
    let draws := List.map (fun (_, l) => l) dirty in
    stop 6;
    let (eqp, ms1) := lazy_match! body with
    | EDone (Core ?r1 ?f1 ?pc1 ?fc1 ?rv1) =>
        (if Constr.equal f1 f then () else sf_fail "F changed");
        (if Constr.equal fc1 fc then () else sf_fail "fcsr changed");
        (if Constr.equal rv1 rv then () else sf_fail "resv changed");
        let rdc := match rdpath with
          | Some p => [(p, tree_get p r1)]
          | None => (if Constr.equal r1 rnew then () else sf_fail "changed registers"); []
          end in
        let lcomps := List.append rdc dirty in
        stop 61;
        let dpc := tm "direct_pc" (fun () => direct_pc x i pc sz pc1) in
        stop 62;
        let pcsmall := match dpc with None => true | _ => false end in
        let raws := List.append (List.map (fun (_, v) => v) lcomps) (if pcsmall then [pc1] else []) in
        let k := List.length raws in
        (match raws with [] => () | _ => () end);
        let (norms, hj) := match raws with
          | [] => ([], gref reference:(I))
          | [v] =>
              (match (lazy_match! i with OpImm ALU_ADD _ _ _ => tm "direct" (fun () => direct_addi x z v) | _ => None end) with
               | Some (vn, pf) => ([vn], pf)
               | None => joint (fun () => sf_passes x z i) [(wd, v)]
               end)
          | _ => joint (fun () => sf_passes x z i) (List.map (fun v => (wd, v)) raws)
          end in
        let lnorms := List.firstn (List.length lcomps) norms in
        let pcn := match dpc with
          | Some (pcn, _) => pcn
          | None => List.last norms
          end in
        let r1n := List.fold_left2 (fun t (p, _) vn => tree_set p vn t) r1 lcomps lnorms in
        let ms1 := mk_app cms [| r1n; f; pcn; fc; rv; m; ro |] in
        stop 63;
        let e1 :=
          match raws with
          | [] => None
          | _ =>
              let tys := List.map (fun _ => wd) raws in
              let projs := tup_proj tys (mk_rel 1) in
              let lprojs := List.firstn (List.length lcomps) projs in
              let rh := List.fold_left2 (fun t (p, _) pr => tree_set p pr t) r1 lcomps lprojs in
              let pch := if pcsmall then List.last projs else (match dpc with Some (_, None) => pcn | _ => pc1 end) in
              let fn := mk_lam @t (tup_ty tys) (mk_app ok [| mr; mk_app cms [| rh; f; pch; fc; rv; m; ro |] |]) in
              let (_, traw) := tup (List.map (fun v => (wd, v)) raws) in
              let (_, tnorm) := tup (List.map (fun v => (wd, v)) norms) in
              Some (mk_app (gref reference:(sf_congT)) [| tup_ty tys; fn; traw; tnorm; hj |], pch)
          end in
        let eqp := match dpc with
          | Some (_, Some pf) =>
              let fn2 := mk_lam @y wd (mk_app ok [| mr; mk_app cms [| r1n; f; mk_rel 1; fc; rv; m; ro |] |]) in
              let e2 := mk_app (gref reference:(sf_cong1)) [| fn2; pc1; pcn; pf |] in
              (match e1 with
               | None => e2
               | Some (e, _) =>
                   mk_app (gref reference:(sf_transMR)) [| mk_app ok [| mr; mk_app cms [| r1; f; pc1; fc; rv; m; ro |] |];
                             mk_app ok [| mr; mk_app cms [| r1n; f; pc1; fc; rv; m; ro |] |]; mk_app ok [| mr; ms1 |]; e; e2 |]
               end)
          | _ =>
              (match e1 with
               | None => mk_app (gref reference:(sf_refl)) [| mk_app ok [| mr; ms1 |] |]
               | Some (e, _) => e
               end)
          end in
        (eqp, ms1)
    | ELoad ?n ?a ?kk =>
        (let q' := eval cbv beta iota delta [tset mkR] in $q in if Constr.equal q q' then () else sf_fail "load: Q has mkR/redexes");
        let rdv := match rd with Some rd => rd | None => sf_fail "load to x0" end in
        let rp := match rdpath with Some p => p | None => sf_fail "load to x0" end in
        let (r1, f1, pc1, fc1, rv1) := match Constr.Unsafe.kind kk with
          | Constr.Unsafe.Lambda _ kb =>
              lazy_match! kb with
              | EDone (Core ?r1 ?f1 ?pc1 ?fc1 ?rv1) => (r1, f1, pc1, fc1, rv1)
              | _ => sf_fail "load shape"
              end
          | _ => sf_fail "load shape"
          end in
        (if Constr.equal f1 f then () else sf_fail "F changed");
        (if Constr.equal fc1 fc then () else sf_fail "fcsr changed");
        (if Constr.equal rv1 rv then () else sf_fail "resv changed");
        let fv := match Constr.Unsafe.kind r1 with
          | Constr.Unsafe.App h args => if Int.equal (Array.length args) 5 then sf_get args 3 else sf_fail "load shape"
          | _ => sf_fail "load shape"
          end in
        let nb := eval cbv beta iota delta [width_bytes] in (width_bytes $n) in
        let ext := match Constr.Unsafe.kind '(fun bs : list byte => @bv_extract 64 0 $n (le_bytes_to_word bs)) with
          | Constr.Unsafe.Lambda _ eb => eb
          | _ => sf_fail "ext"
          end in
        let fl := mk_lam @bs '(list byte) (Constr.Unsafe.substnl [ext] 0 fv) in
        let lg := mk_app (gref reference:(sf_load_goal)) [| segs; m; a; nb; fl |] in
        let owd := mk_app (gref reference:(option)) [| wd |] in
        let direct := match draws with [] => tm "directld" (fun () => sf_direct_load x z segs m a nb fl n) | _ => None end in
        (if sf_timing then (match direct with Some _ => printf "DIRECT-LD yes" | None => printf "DIRECT-LD no %t draws %i" i (List.length draws) end) else ());
        let (norms, hj) := match direct with
          | Some (vl0, pf) => ([mk_app (gref reference:(Some)) [| wd; vl0 |]], pf)
          | None =>
              let vt := mk_vt x in
              joint (fun () => sf_norm_load2 vt z i) ((owd, lg) :: List.map (fun v => (wd, v)) draws)
          end in
        let (vl, dnorms) := match norms with
          | sv :: dn => (lazy_match! sv with Some ?e => e | _ => sf_fail "load result" end, dn)
          | [] => sf_fail "load result"
          end in
        let pcn := match direct_pc x i pc sz pc1 with Some (pcn, None) => pcn | _ => sf_fail "load pc" end in
        let core_pair := mk_app (gref reference:(prod)) [| gref reference:(core); ty_mem |] in
        let kt := mk_lam @x wd (mk_app ok [| core_pair;
                     mk_app (gref reference:(pair)) [| gref reference:(core); ty_mem;
                        mk_app (gref reference:(Core)) [| mk_app (gref reference:(bvmap_set)) [| '5%N; wd; rdv; mk_rel 1; rnew |]; f; pc1; fc; rv |]; m |] |]) in
        let r1v := tree_set rp vl rnew in
        let r1n := List.fold_left2 (fun t p vn => tree_set p vn t) r1v dpaths dnorms in
        let ms1 := mk_app cms [| r1n; f; pcn; fc; rv; m; ro |] in
        let (h1, ek) := match draws with
          | [] => (hj, mk_app (gref reference:(sf_refl)) [| mk_app ok [| mr; ms1 |] |])
          | _ =>
              let tys := List.map (fun _ => wd) draws in
              let tyl := tup_ty tys in
              let (_, traw) := tup (List.map (fun v => (wd, v)) draws) in
              let (_, tnorm) := tup (List.map (fun v => (wd, v)) dnorms) in
              let sv := mk_app (gref reference:(Some)) [| wd; vl |] in
              let h1 := pair_eq1 owd tyl lg sv traw tnorm hj in
              let h2 := pair_eq2 owd tyl lg sv traw tnorm hj in
              let projs := tup_proj tys (mk_rel 1) in
              let rh := List.fold_left2 (fun t p pr => tree_set p pr t) r1v dpaths projs in
              let fn := mk_lam @t tyl (mk_app ok [| mr; mk_app cms [| rh; f; pcn; fc; rv; m; ro |] |]) in
              (h1, mk_app (gref reference:(sf_congT)) [| tyl; fn; traw; tnorm; h2 |])
          end in
        (mk_app (gref reference:(sf_install_load)) [| segs; ro; m; a; nb; fl; vl; kt; mk_app ok [| mr; ms1 |]; h1; ek |], ms1)
    | EStore ?n ?a ?v (EDone (Core ?r1 ?f1 ?pc1 ?fc1 ?rv1)) =>
        (if Constr.equal f1 f then () else sf_fail "F changed");
        (if Constr.equal fc1 fc then () else sf_fail "fcsr changed");
        (if Constr.equal rv1 rv then () else sf_fail "resv changed");
        (if Constr.equal r1 rnew then () else sf_fail "store changed registers");
        let nb := eval cbv beta iota delta [width_bytes] in (width_bytes $n) in
        let bs := mk_app (gref reference:(Z_to_le_bytes)) [| nb; mk_app (gref reference:(bv_unsigned)) [| n; v |] |] in
        let sg := mk_app (gref reference:(sf_store_goal)) [| segs; m; a; nb; bs |] in
        let omem := mk_app (gref reference:(option)) [| ty_mem |] in
        let direct := match draws with [] => tm "directst" (fun () => sf_direct_store x segs m a nb n v) | _ => None end in
        (if sf_timing then (match direct with Some _ => printf "DIRECT-ST yes" | None => printf "DIRECT-ST no %t draws %i v %t" i (List.length draws) v end) else ());
        let (norms, hj) := match direct with
          | Some (mn0, pf) => ([mk_app (gref reference:(Some)) [| ty_mem; mn0 |]], pf)
          | None =>
              let vt := mk_vt x in
              joint (fun () => sf_norm_store2 vt i) ((omem, sg) :: List.map (fun v => (wd, v)) draws)
          end in
        let (mn, dn1) := match norms with
          | sm :: dn => (lazy_match! sm with Some ?e => e | _ => sf_fail "store result" end, dn)
          | [] => sf_fail "store result"
          end in
        let (dnorms, hz) := match draws with
          | [] => ([], None)
          | _ => if z then
                   (let (dn2, h2) := joint (fun () => sf_zpasses x) (List.map (fun v => (wd, v)) dn1) in (dn2, Some (dn1, h2)))
                 else (dn1, None)
          end in
        let pcn := match direct_pc x i pc sz pc1 with Some (pcn, None) => pcn | _ => sf_fail "store pc" end in
        let core_pair := mk_app (gref reference:(prod)) [| gref reference:(core); ty_mem |] in
        let kt := mk_lam @x ty_mem (mk_app ok [| core_pair;
                     mk_app (gref reference:(pair)) [| gref reference:(core); ty_mem; mk_app (gref reference:(Core)) [| rnew; f; pc1; fc; rv |]; mk_rel 1 |] |]) in
        let r1n := List.fold_left2 (fun t p vn => tree_set p vn t) rnew dpaths dnorms in
        let ms1 := mk_app cms [| r1n; f; pcn; fc; rv; mn; ro |] in
        let (h1, ek) := match draws with
          | [] => (hj, mk_app (gref reference:(sf_refl)) [| mk_app ok [| mr; ms1 |] |])
          | _ =>
              let tys := List.map (fun _ => wd) draws in
              let tyl := tup_ty tys in
              let (_, traw) := tup (List.map (fun v => (wd, v)) draws) in
              let (_, tn1) := tup (List.map (fun v => (wd, v)) dn1) in
              let (_, tnorm) := tup (List.map (fun v => (wd, v)) dnorms) in
              let sm := mk_app (gref reference:(Some)) [| ty_mem; mn |] in
              let h1 := pair_eq1 omem tyl sg sm traw tn1 hj in
              let h2 := pair_eq2 omem tyl sg sm traw tn1 hj in
              let h2 := match hz with
                | None => h2
                | Some (_, hz2) => mk_app (gref reference:(sf_trans)) [| tyl; traw; tn1; tnorm; h2; hz2 |]
                end in
              let projs := tup_proj tys (mk_rel 1) in
              let rh := List.fold_left2 (fun t p pr => tree_set p pr t) rnew dpaths projs in
              let fn := mk_lam @t tyl (mk_app ok [| mr; mk_app cms [| rh; f; pcn; fc; rv; mn; ro |] |]) in
              (h1, mk_app (gref reference:(sf_congT)) [| tyl; fn; traw; tnorm; h2 |])
          end in
        (mk_app (gref reference:(sf_install_store)) [| segs; ro; m; a; nb; bs; mn; kt; mk_app ok [| mr; ms1 |]; h1; ek |], ms1)
    | _ => sf_fail "raw shape"
    end in
    (if (x.(lit_delta)).(contents) then
       (if has_litself x ms1 then sf_fail "litself delta-instance in Q and a syntactic instance in the new state" else ())
     else ());
    stop 7;
    tm "install" (fun () =>
      let k := tm "k" (fun () => strip_cast open_constr:(_ : evt $segs $q $ms1)) in
      let term := mk_app (gref reference:(sf_evt_step)) [| segs; q; r; f; mk_app (gref reference:(Z_to_bv)) [| x.(c_n64); pc |]; fc; rv; m; ro; w; i; sz; ms1; fwp; ecp; dcp; eqp; k |] in
      (if sf_check then
         match Constr.Unsafe.check term with
         | Val _ => ()
         | Err e => printf "STEPFAST-ILLTYPED %a" (fun () e => Message.of_exn e) e; sf_fail "ill-typed"
         end
       else ());
      match Constr.Unsafe.kind k with
      | Constr.Unsafe.Evar ev _ => tm "exact" (fun () => Std.exact_no_check term; Control.new_goal ev)
      | _ => sf_fail "install: continuation"
      end);
    stop 8;
    tm "clear" (fun () => Std.clear (clear_hyps.(contents)));
    stop 9;
    tm "post" (fun () => lazy_match! goal with
       | [ |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ _) _) ] => ltac1:(iv |- mem_after_store_opt; post_step iv) iv
       | [ |- _ ] => ()
       end);
    (if z then
       lazy_match! goal with
       | [ |- evt ?segs' ?q' (MS ?r' ?f' ?pc' ?fc' ?rv' ?m' ?ro') ] =>
           if Constr.is_var m' then () else
           let (h, mn) := small_goal (fun () => ltac1:(zsimp)) m' '(word -> option byte) in
           let k := strip_cast open_constr:(_ : evt $segs' $q' (MS $r' $f' $pc' $fc' $rv' $mn $ro')) in
           let term := mk_app '@sf_evt_mem [| segs'; q'; r'; f'; pc'; fc'; rv'; m'; mn; ro'; Control.hyp h; k |] in
           match Constr.Unsafe.kind k with
           | Constr.Unsafe.Evar ev _ => Std.exact_no_check term; Control.new_goal ev; Std.clear [h]
           | _ => sf_fail "install: continuation"
           end
       end
     else ())
  | [ |- _ ] => sf_fail "goal shape"
  end.

Ltac2 sf_step (z : bool) : unit :=
  let ph := { contents := 0 } in
  if Bool.neg sf_debug then sf_step_ ph z else
  Control.plus (fun () => sf_step_ ph z)
    (fun e => (if sf_debug then
                 (lazy_match! goal with
                  | [ |- evt _ _ (MS _ _ ?pc _ _ _ _) ] => printf "STEPFAST-PHASE %i at pc %t" (ph.(contents)) pc
                  | [ |- _ ] => printf "STEPFAST-PHASE %i" (ph.(contents))
                  end) else ()); Control.zero e).


Ltac step_core_old segs R F pc fc rv m ro :=
  let fw := eval vm_compute in (fetch_word segs (Z_to_bv 64 pc)) in
  lazymatch fw with
  | Some ?w =>
    let ec := eval vm_compute in (is_ecall w) in
    lazymatch ec with
    | false =>
      let d := eval vm_compute in (decode_any w) in
      lazymatch d with
      | Some (?i, ?sz) =>
        eapply (evt_step_gen segs _ R F (Z_to_bv 64 pc) fc rv m ro w i sz);
        [ vm_compute; reflexivity | vm_compute; reflexivity | vm_compute; reflexivity
        | exec_pre i;
          exec_cbv; simp_is_x0; simp_regs; vnorm_for i;
          try solve_load; try solve_store;
          reflexivity
        | simp_regs; vnorm_for i; mem_after_store_opt; post_step i ]
      | None => fail "undecodable instruction at" pc
      end
    | true => fail "ecall at" pc
    end
  | None => fail "no instruction at" pc
  end.

Ltac sf_old_step :=
  lazymatch goal with
  | |- evt ?segs ?Q (MS ?R ?F (Z_to_bv 64 ?pc) ?fc ?rv ?m ?ro) => step_core_old segs R F pc fc rv m ro
  | |- evt _ _ (MS _ _ ?pc _ _ _ _) => fail "pc is not a literal:" pc
  end.
Ltac sf_old_zstep := sf_old_step; zsimp.


Ltac2 hyps_equal (h1 : (ident * constr option * constr) list) (h2 : (ident * constr option * constr) list) : bool :=
  if Int.equal (List.length h1) (List.length h2) then
    List.for_all2 (fun (a : ident * constr option * constr) (b : ident * constr option * constr) =>
       let (ia, ba, ta) := a in let (ib, bb, tb) := b in
       if Ident.equal ia ib then
         if Constr.equal ta tb then
           match ba, bb with
           | None, None => true
           | Some x, Some y => Constr.equal x y
           | _, _ => false
           end
         else false
       else false) h1 h2
  else false.

Ltac2 sf_old (z : bool) : unit := if z then ltac1:(sf_old_zstep) else ltac1:(sf_old_step).

Ltac2 sf_dual (z : bool) : unit :=
  let g0 := Control.goal () in
  let res := Control.case (fun () =>
     sf_step z;
     let g := Control.goal () in
     let hs := Control.hyps () in
     Control.zero (SF_Captured g hs)) in
  match res with
  | Val _ => sf_fail "impossible"
  | Err e =>
      match e with
      | SF_Captured gf hf =>
          sf_old z;
          let go := Control.goal () in
          let ho := Control.hyps () in
          if Constr.equal gf go then
            (if hyps_equal hf ho then printf "STEPFAST-OK" else
               printf "STEPFAST-MISMATCH(hyps) at %t" g0)
          else
            let qev (g : constr) := match Constr.Unsafe.kind g with
              | Constr.Unsafe.App f args =>
                  if Int.equal (Array.length args) 3 then (if is_k (kof reference:(evt)) f then Some (Array.get args 0, Array.get args 2) else None)
                  else None
              | _ => None end in
            match qev gf, qev go with
            | Some (s1, ms1), Some (s2, ms2) =>
                if Constr.equal s1 s2 then
                  (if Constr.equal ms1 ms2 then
                     (if hyps_equal hf ho then printf "STEPFAST-OK(evarQ)" else printf "STEPFAST-MISMATCH(hyps) at %t" g0)
                   else printf "STEPFAST-MISMATCH(goal) at %t@ FAST: %t@ OLD: %t" g0 gf go)
                else printf "STEPFAST-MISMATCH(goal) at %t@ FAST: %t@ OLD: %t" g0 gf go
            | _, _ => printf "STEPFAST-MISMATCH(goal) at %t@ FAST: %t@ OLD: %t" g0 gf go
            end
      | _ =>
          printf "STEPFAST-FALLBACK %a" (fun () e => Message.of_exn e) e;
          sf_old z
      end
  end.

Ltac2 mutable sf_mode : int := 1.

Ltac2 sf_core1 (z : bool) : unit :=
  if Int.equal sf_mode 0 then sf_old z
  else if Int.equal sf_mode 1 then
    Control.once (fun () =>
      Control.plus (fun () => sf_step z)
        (fun e => (if sf_debug then printf "STEPFAST-FALLBACK %a" (fun () e => Message.of_exn e) e else ()); sf_old z))
  else sf_dual z.

Ltac2 sf_core (z : bool) : unit := Control.enter (fun () => sf_core1 z).

Ltac sf_step_dual := ltac2:(sf_dual false).
Ltac sf_zstep_dual := ltac2:(sf_dual true).
Ltac sf_step_fast := ltac2:(sf_step false).
Ltac sf_zstep_fast := ltac2:(sf_step true).

Ltac step_core_of_stepfast segs R F pc fc rv m ro := ltac2:(sf_core false).
Local Ltac step_core segs R F pc fc rv m ro ::= step_core_of_stepfast segs R F pc fc rv m ro.
Ltac zstep_of_stepfast := ltac2:(sf_core true).
Local Ltac zstep ::= zstep_of_stepfast.
End StepFast.
